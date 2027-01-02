module

public import Shannon.Branched.Accounts
public import Shannon.Branched.Pairs

@[expose] public section

/-! # Real earnings in successive reads -/

namespace Shannon.Probe.Bin
noncomputable section
open Set MeasureTheory intervalIntegral

def num (k : ℕ) : ℝ := (k:ℝ)/D

lemma Dpos : 0 < (D:ℝ) := by norm_num [D]
lemma Npos : 0 < (N:ℝ) := by norm_num [N]

namespace Row

def sound (r : Row) : Prop := 0 < r.lo ∧ r.lo < r.hi ∧ 5*r.hi ≤ 2*D ∧ 0 < r.b ∧ 0 < r.a

variable (r : Row)
def L := num r.lo
def H := num r.hi
def center := (r.L+r.H)/2
def scale := num r.a
def speed := num r.b
def step : Step ℝ := ⟨num r.d,r.speed,r.scale⟩
def point (m : Bool) (x : ℝ) := r.step.start m + r.speed*x
def call (m : Bool) (F : ℝ → ℝ) (x t : ℝ) := F ((r.point m x - t)/r.scale)

variable {r}
lemma params (hr : r.sound) :
    0 < r.L ∧ r.L < r.H ∧ r.H ≤ 0.4 ∧ 0 < r.speed ∧ 0 < r.scale := by
  obtain ⟨a,b,c,d,e⟩ := hr
  have hc : 5*(r.hi:ℝ) ≤ 2*D := by exact_mod_cast c
  have hd := Dpos
  unfold L H num speed scale num
  exact ⟨by positivity,(div_lt_div_iff_of_pos_right hd).mpr (by exact_mod_cast b),
    (div_le_iff₀ hd).mpr (by linarith),by positivity,by positivity⟩

lemma center_range (hr : r.sound) : 0 < r.center ∧ r.center ≤ 0.4 := by
  obtain ⟨a,b,c,_⟩ := params hr
  unfold center
  constructor <;> linarith

lemma call_anti {F : ℝ → ℝ} (hF : Monotone F) (hr : r.sound) (m x) :
    Antitone (r.call m F x) := fun _ _ h =>
  hF (div_le_div_of_nonneg_right (by linarith) (params hr).2.2.2.2.le)

end Row

def Bounded (F : ℝ → ℝ) := Monotone F ∧ ∀ x, F x ∈ Icc (0:ℝ) 1

def clip (m : Bool) (F : ℝ → ℝ) (x : ℝ) :=
  if 0 < x then if len m < x then 1 else F x else 0

lemma Bounded.clip_bound {F : ℝ → ℝ} (h : Bounded F) (m) : Bounded (clip m F) := by
  have ha : ∀ x y, x ≤ y → F x ≤ F y := h.1
  have hb (x) := mem_Icc.mp (h.2 x)
  constructor
  · intro x y he
    unfold clip
    split_ifs <;> first | exact ha x y he | grind
  intro x
  unfold clip
  split_ifs <;> first | exact h.2 _ | simp

lemma area_bounds {p : ℝ → ℝ} (ha : Antitone p) (hb : ∀ x, p x ∈ Icc (0:ℝ) 1)
    {l u : ℝ} (h : l ≤ u) : (∫ t in l..u, p t) ∈ Icc (0:ℝ) (u-l) := by
  refine ⟨integral_nonneg h (fun x _ => (hb x).1),?_⟩
  have hi := integral_mono_on_of_le_Ioo (μ := volume) h ha.intervalIntegrable
    intervalIntegrable_const (fun x _ => (hb x).2)
  simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_one] using hi

variable {r : Row} [regime : Policy] (V : Prices)

def Row.rate (r : Row) := price V r.L r.H
def Row.nextReal (r : Row) (m : Bool) (F : ℝ → ℝ) (x : ℝ) :=
  income r.L r.H (saved V) m (r.call m F x) / r.rate V

lemma Row.rate_bounds (hr : r.sound) : 1 ≤ r.rate V ∧ 1+r.center*saved V ≤ r.rate V := by
  obtain ⟨a,b,c,_⟩ := params hr
  have h : 1+r.center*saved V ≤ r.rate V := slope_price V a b c
  exact ⟨(le_add_of_nonneg_right (mul_nonneg (center_range hr).1.le (saved_nonneg V))).trans h,h⟩


lemma Row.next_bounded {F : ℝ → ℝ} (hr : r.sound) (hf : Bounded F) (m : Bool) :
    Bounded (r.nextReal V m F) := by
  obtain ⟨a,b,c,d,e⟩ := params hr
  have hv := rate_bounds V hr
  have hh : 0 < r.rate V := by linarith [hv.1]
  have hc : 0 ≤ r.L := a.le
  have hd : 0 ≤ r.H := (a.trans b).le
  have he : 0 ≤ 1-r.L := by linarith
  have hg : 0 ≤ 1-r.H := by linarith
  have hq := center_range hr
  have hr' : 2-3/5*r.center ≤ 2 := by linarith [hq.1]
  constructor
  · intro x y hxy
    have hi {l u : ℝ} (h : l ≤ u) :
        (∫ t in l..u, r.call m F x t) ≤ ∫ t in l..u, r.call m F y t := by
      apply integral_mono_on_of_le_Ioo h (call_anti hf.1 hr m x).intervalIntegrable
        (call_anti hf.1 hr m y).intervalIntegrable
      intro t _
      apply hf.1
      apply div_le_div_of_nonneg_right _ e.le
      unfold point
      linarith [mul_le_mul_of_nonneg_left hxy d.le]
    apply div_le_div_of_nonneg_right _ hh.le
    unfold income
    split
    · exact div_le_div_of_nonneg_right
        (add_le_add (add_le_add (hi hc) (hi he)) (add_le_add (hi hd) (hi hg))) (by norm_num)
    exact add_le_add (hi zero_le_one) (max_le_max le_rfl (add_le_add (hi hr') le_rfl))
  intro x
  rw [nextReal,mem_Icc,le_div_iff₀ hh,zero_mul,div_le_one hh]
  have hi {l u : ℝ} (h : l ≤ u) := area_bounds (call_anti hf.1 hr m x)
    (fun _ => hf.2 _) h
  unfold income
  split
  · unfold twice area
    constructor <;> linarith [mem_Icc.mp (hi hc),mem_Icc.mp (hi he),mem_Icc.mp (hi hd),
      mem_Icc.mp (hi hg),hv.1]
  have hx := mem_Icc.mp (hi zero_le_one)
  have ha : extra (r.call m F x) (saved V) r.center ≤ r.center * saved V := by
    apply max_le (mul_nonneg hq.1.le (saved_nonneg V))
    linarith [(hi hr').2]
  exact ⟨add_nonneg hx.1 (le_max_left ..),
    (add_le_add (by simpa [area] using hx.2) ha).trans hv.2⟩

def model (m : Bool) : List Row → ℝ → ℝ
  | [] => fun _ => 0
  | r::rs => r.nextReal V m (clip m (model m rs))

lemma model_bounded {rs : List Row} (h : ∀ r ∈ rs, r.sound) (m) : Bounded (model V m rs) := by
  induction rs with
  | nil => exact ⟨monotone_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  | cons r rs ih =>
    exact Row.next_bounded V (h r (by simp))
      ((ih (fun x hx => h x (List.mem_cons_of_mem _ hx))).clip_bound m) m

lemma clipped {M : Mix V} {m : Bool} {F : ℝ → ℝ}
    (h : ∀ x, F x ≤ M.value m (flip m x)) (x : ℝ) :
    clip m F x ≤ (M.map patch).value m (flip m x) := by
  unfold clip
  split
  · rename_i hp
    split
    · rename_i hx
      have h₁ : (M.map patch).value m (flip m x) = 1 := by
        simp only [Mix.value,Mix.map,Function.comp_apply,patch_one _ hx,mul_one]
        exact M.total
      exact h₁.ge
    exact (h x).trans (M.mean_mono fun P => P.patch_le hp)
  exact (M.map patch).vnonneg _ _

theorem earned {rs : List Row} (h : ∀ r ∈ rs, r.sound) :
    ∃ M : Mix V, ∀ m x, model V m rs x ≤ M.value m (flip m x) := by
  induction rs with
  | nil => exact ⟨Mix.first V,fun _ _ => (Mix.first V).vnonneg _ _⟩
  | cons r rs ih =>
    have hr := h r (by simp)
    have hh := fun a ha => h a (List.mem_cons_of_mem r ha)
    obtain ⟨M,hM⟩ := ih hh
    obtain ⟨a,b,c,d,e⟩ := Row.params hr
    let T := (M.map patch).map fun P => P.transform 0 (1/r.scale) (one_div_pos.mpr e)
    obtain ⟨R,hR⟩ := read T a b c
    refine ⟨R.map (fun P => P.transform (num r.d) r.speed d),fun m x => ?_⟩
    let f := clip m (model V m rs)
    have hf := (model_bounded V hh m).clip_bound m
    let s := num r.d+r.speed*flip m x
    have hv : 0 < r.rate V := zero_lt_one.trans_le (Row.rate_bounds V hr).1
    rw [model,Row.nextReal,div_le_iff₀ hv,mul_comm]
    apply hR m s (r.call m f x) (r.call_anti hf.1 hr m x) (fun _ => hf.2 _)
    intro t
    have h' := clipped V (hM m) ((r.point m x-t)/r.scale)
    have eq : flip m ((r.point m x-t)/r.scale) = 0+1/r.scale*(s-flip m t) := by
      cases m <;> simp [s,Row.point,Row.step,Step.start,flip] <;> field_simp; ring
    rw [eq] at h'
    exact h'

lemma total {rs : List Row} (h : ∀ r ∈ rs, r.sound) :
    (∫ t in (0:ℝ)..2, model V false rs t) +
      min (3/5) (∫ t in (0:ℝ)..1, model V true rs t) ≤ 2 + saved V := by
  obtain ⟨M,hM⟩ := earned V h
  have hi (b) : (∫ t in (0:ℝ)..len b, model V b rs t) ≤ M.gross b := by
    have ha (P : Probe V) : Mesh.LocalInt (fun t => P.earn b (flip b t)) :=
      fun _ _ => ⟨P.integ b (by unfold flip; split <;> fun_prop),
        P.integ b (by unfold flip; split <;> fun_prop)⟩
    obtain ⟨hb,hc⟩ := M.integrate _ ha 0 (len b)
    have hh := integral_mono_on_of_le_Ioo (show (0:ℝ) ≤ len b by cases b <;> norm_num [len])
      (model_bounded V h b).1.intervalIntegrable (hb _ _) (fun t _ => hM b t)
    rw [hc] at hh
    cases b <;> simpa only [Mix.gross,len,flip,ite_true,Bool.false_eq_true,
      ite_false,integral_comp_sub_left,sub_self,sub_zero] using hh
  have hc := cap_le M
  unfold Mix.cap at hc
  exact (add_le_add (hi false) (min_le_min le_rfl (hi true))).trans (by linarith)

end
end Shannon.Probe.Bin

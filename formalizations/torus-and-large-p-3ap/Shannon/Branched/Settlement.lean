module

public import Shannon.Branched.Windows

@[expose] public section

/-! # Combining the windows of a single read -/

namespace Shannon.Probe.Bin.Row
noncomputable section
open Set MeasureTheory intervalIntegral

variable (r : Row) (m : Bool) (i : ℕ)

/-- The endpoint expansion must be affordable as soon as it is used. -/
def valid := r.sound ∧ r.lo+r.hi=2*r.e ∧ 5*r.ext=3*r.e ∧
  2*r.e+r.ext ≤ D ∧ 2*r.a*N+(2*r.e+r.ext)*N ≤ r.d*N+r.b*r.k

def win := r.ordinary m i (fun s => s-r.a*size m)

def adj (c : ℝ) := if m then 0 else if r.k ≤ i then r.center*(c-3/5) else 0

def stretch := if m then (1:ℝ) else 1+num r.ext

def out (g : ℕ → ℝ) :=
  if m then 4*g 0 - (g r.lo+g (D-r.lo)+g r.hi+g (D-r.hi))
  else 2*(g 0-g D)+(if r.k ≤ i then 2*(g (2*D-r.ext)-g (2*D)) else 0)

lemma four {g : ℕ → ℕ} (h : Antitone g) :
    g r.lo+g (D-r.lo)+g r.hi+g (D-r.hi) ≤ 4*g 0 := by
  have a := h (Nat.zero_le r.lo)
  have b := h (Nat.zero_le (D-r.lo))
  have c := h (Nat.zero_le r.hi)
  have d := h (Nat.zero_le (D-r.hi))
  omega

lemma win_out : (r.win m i:ℝ) = r.out m i (fun s => r.top m i s) := by
  have ht : Antitone (r.top m i) :=
    fun _ _ h => Nat.sub_le_sub_right (r.t_anti m i h) _
  unfold win ordinary out
  cases m
  · have hb := ht (Nat.zero_le D)
    have hc := ht (Nat.sub_le _ r.ext : 2*D-r.ext ≤ 2*D)
    unfold top at hb hc ⊢
    simp only [Bool.false_eq_true,ite_false]
    split <;> simp [Nat.cast_sub hb,Nat.cast_sub hc]
  · have h := r.four ht
    unfold top at h ⊢
    simp only [ite_true,Nat.cast_sub h,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]

variable {r m i}
lemma form_out (hr : r.sound) (w : ℕ → ℝ) (Y : ℕ → ℕ → ℕ) :
    form w (fun j => r.ordinary m i (prim (Y j) r.a (size m))) =
    r.out m i (r.prefixVal w Y m i) := by
  have ha := hr.2.2.2.2
  let g := fun j s => prim (Y j) r.a (size m) (r.t m i s)
  have hg (j) : Antitone (g j) := (prim_mono _ ha _).comp_antitone (r.t_anti m i)
  unfold ordinary out prefixVal
  cases m
  · have hb (j) := hg j (Nat.zero_le D)
    have hc (j) := hg j (Nat.sub_le _ r.ext : 2*D-r.ext ≤ 2*D)
    unfold g at hb hc
    simp only [Bool.false_eq_true,ite_false] at hb hc ⊢
    split <;> simp only [form_add,form_mul,form_sub _ _ _ hb,form_sub _ _ _ hc,
      Nat.cast_ofNat]
    simp [form]
  · have h (j) := r.four (hg j)
    unfold g at h
    simp only [ite_true,form_sub _ _ _ h,form_add,form_mul,Nat.cast_ofNat]

lemma out_plus (r : Row) (m i) (f g : ℕ → ℝ) (v : ℝ) :
    r.out m i f + v*r.out m i g = r.out m i (fun x => f x+v*g x) := by
  unfold out
  split_ifs <;> ring

lemma amounts (h : r.valid) : num r.e = r.center ∧ num r.ext = 3/5*r.center := by
  have a : (r.lo:ℝ)+r.hi = 2*r.e := by exact_mod_cast h.2.1
  have b : 5*(r.ext:ℝ) = 3*r.e := by exact_mod_cast h.2.2.1
  unfold center L H num
  have hd := Dpos
  constructor <;> field_simp <;> linarith

lemma lengths (h : r.valid) :
    num (D-r.lo) = 1-r.L ∧ num (D-r.hi) = 1-r.H ∧
    num (2*D-r.ext) = 2-3/5*r.center := by
  have hd := Dpos
  rw [← (amounts h).2]
  obtain ⟨⟨_,h₁,h₂,_⟩,_,_,h₃,_⟩ := h
  unfold num L H num
  rw [Nat.cast_sub (by omega : r.lo ≤ D),Nat.cast_sub (by omega : r.hi ≤ D),
    Nat.cast_sub (by omega : r.ext ≤ 2*D)]
  push_cast
  constructor
  · field_simp
  constructor <;> field_simp

lemma endpoints : num 0 = 0 ∧ num D = 1 ∧ num (2*D) = 2 := by norm_num [num,D]

lemma out_bound (h : r.valid) {e k v : ℝ} (he : 0 ≤ e) (hk : 0 ≤ k) (hv : 0 ≤ v)
    (g : ℕ → ℝ) (p : ℝ → ℝ) (c : ℝ)
    (hg : ∀ s t, s ≤ t → g s - g t ≤
      v*((∫ x in num s..num t, p x) + e*(num t-num s) + r.scale*error k)) :
    r.out m i g + 2*v*r.adj m i c ≤
      2*v*(income r.L r.H c m p + (r.stretch m*e + 2*r.scale*error k)) := by
  have ⟨a,b,d⟩ := lengths h
  have ⟨z,n,t⟩ := endpoints
  have ext := (amounts h).2
  have hl : num r.lo = r.L := rfl
  have hh : num r.hi = r.H := rfl
  have ht : 0 ≤ num r.ext := by unfold num; positivity
  have hs := (params h.1).2.2.2.2
  have hext := mul_nonneg hv (mul_nonneg he ht)
  have hx : 0 ≤ v*r.scale*error k := by unfold error; positivity
  cases m
  · have h₁ := hg _ _ (Nat.zero_le D)
    have h₂ := hg _ _ (Nat.sub_le (2*D) r.ext)
    rw [z,n] at h₁
    rw [d,t] at h₂
    simp only [out,adj,income,area,extra,stretch,ext,center,Bool.false_eq_true,ite_false] at *
    let y := (∫ x in 2-3/5*((r.L+r.H)/2)..2, p x) + (r.L+r.H)/2*(c-3/5)
    have hy := mul_le_mul_of_nonneg_left (le_max_right 0 y) hv
    have hz := mul_le_mul_of_nonneg_left (le_max_left 0 y) hv
    unfold y at hy hz
    split
    · linarith only [h₁,h₂,hy]
    linarith only [h₁,hext,hx,hz]
  have hl₁ := hg _ _ (Nat.zero_le r.lo)
  have hl₂ := hg _ _ (Nat.zero_le (D-r.lo))
  have hh₁ := hg _ _ (Nat.zero_le r.hi)
  have hh₂ := hg _ _ (Nat.zero_le (D-r.hi))
  simp only [out,adj,income,twice,area,stretch,z,a,b,hl,hh,ite_true] at hl₁ hl₂ hh₁ hh₂ ⊢
  linarith only [hl₁,hl₂,hh₁,hh₂]

lemma bound (h : r.valid) {F : ℝ → ℝ} (hf : Bounded F)
    {k : ℝ} (hk : Regular k F) {v e : ℝ} (hv : 0 ≤ v) (he : 0 ≤ e)
    {w : ℕ → ℝ} {Y : ℕ → ℕ → ℕ}
    (hp : ∀ j ≤ size m, nodes w Y j ≤ v*(F (Bin.point j 0)+e)) (c : ℝ) :
    form w (fun j => r.ordinary m i (prim (Y j) r.a (size m))) +
      2*r.a*v*r.win m i + 4*r.a*D*N*v*r.adj m i c ≤
    4*r.a*D*N*v*(income r.L r.H c m (r.call m (clip m F) (Bin.point i 0)) +
      (r.stretch m*e + 2*r.scale*error k)) := by
  have hk' : 0 ≤ k := by
    obtain ⟨_,_,a,_⟩ := hk
    obtain ⟨_,b,_⟩ := a 0
    exact b.1.trans b.2
  rw [form_out h.1,win_out,out_plus,show (4:ℝ)*r.a*D*N*v=2*(2*r.a*D*N*v) by ring]
  refine out_bound h he hk' (by positivity) _ _ _ ?_
  intro s t hs
  rw [add_sub_add_comm,← mul_sub]
  exact prefix_bound h.1 hf hk hv he hp i hs

end
end Shannon.Probe.Bin.Row

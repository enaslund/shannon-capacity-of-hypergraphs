module

public import Shannon.Cuts
public import Shannon.Board

@[expose] public section

/-! # Reading the first digit and charging its attached group -/

namespace Shannon.Row
noncomputable section
open Set MeasureTheory Alphabet Filter Topology Shannon.Tree

namespace Law
variable {p e e' : Law} {H F G : Family} {x y r : ℝ} {X : Tree}

lemma admissible_le (h : p.admissible e H F x r X)
    (ha : e'.A y ≤ e.A x) (hd : e'.d ≤ e.d)
    (hu : ∀ t, e.Φ x t ≤ e'.Φ y t) : p.admissible e' H F y r X := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨a,fun h => (b (by linarith)).mono le_rfl (hu _)⟩
  exact .inr ⟨by linarith,fun h => (b (by linarith)).mono le_rfl
    (sub_le_sub_left (hu _) _)⟩

lemma admissible_mono (h : p.admissible e H F x r X) (hx : x ≤ y) :
    p.admissible e H F y r X := by
  apply admissible_le h (e.A_anti hx) le_rfl
  intro t
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx e.eta)

def strict (e : Law) (G : Family) (x r : ℝ) (A : Tree) :=
  e.b x-r ≤ 3*e.D → (2:ℕ) • A ∈ room G (e.fee x (e.b x-r))

lemma nearby {ι : Type} {l : Filter ι} {f : ι → ℝ} {g : ι → Tree}
    (h : e.strict G x r X) (hf : Tendsto f l (𝓝 r)) (hg : Tendsto g l (𝓝 X)) :
    ∀ᶠ i in l, e.charge G x (f i) (g i) := by
  have ht := hf.const_sub (e.b x)
  by_cases d : e.b x-r ≤ 3*e.D
  · have hs : Tendsto (fun i => e.fee x (e.b x-f i)) l (𝓝 (e.fee x (e.b x-r))) :=
      (((ht.const_mul _).sub_const _).add_const _)
    exact (room_near (h d) hs (hg.const_smul (2:ℕ))).mono fun i hi _ => hi
  exact (ht.eventually (lt_mem_nhds (not_le.mp d))).mono fun i hi t => (not_lt.mpr t.le hi).elim

variable [regime : Policy] (V : Prices)

lemma strict_free (h : 3*e.D < e.b x-r) : Offer V 1 (e.strict G x r) :=
  Offer.free fun _ hl => (h.not_ge hl).elim

lemma strict_paid {a : ℝ} (h : a ≤ cash V G (e.fee x (e.b x-r))) :
    Offer V a (e.strict G x r) := by
  apply ((Offer.cash h).pull (k := 2) (n := 1) (by norm_num) 0).weaken
  intro u hu _
  simpa [two_zsmul,two_smul] using hu

end Law

namespace Frame
variable {p : Law} (S : Frame p) (e : Law) (H F : Family)
  (x : ℝ) (K : ℝ → Tree → Prop)

def row := {X : Tree | ∃ r, head X = angle r ∧ K r (branch false X) ∧
  S.Slot H F r (branch true X) ∧ p.admissible e H F x r (branch true X)}

variable {S e H F x K} {r : ℝ} {A Y : Tree}

structure Limits (S : Frame p) (e : Law) (x : ℝ) : Prop where
  left : e.A x ≤ S.a
  min : -1/2 ≤ S.a
  right : S.a+S.J ≤ e.b x

lemma sub_step {y : ℝ} {G : Family} (h : S.Limits e x) (hx : x ≤ y)
    (hk : ∀ r A, K r A → e.charge G y r A) :
    S.row e H F x K ⊆ p.step e H G F y := by
  rintro X ⟨r,hr,ha,hs,hu⟩
  obtain ⟨a,b⟩ := hs.range
  exact ⟨y,le_rfl,r,hr,⟨by linarith [h.left,e.A_anti hx],by linarith [h.right,e.b_mono hx]⟩,
    h.min.trans_lt a,hk _ _ ha,Law.admissible_mono hu hx⟩

/-- Conditions which persist on a neighborhood of a first letter. -/
def attached (K : ℝ → Tree → Prop) (r : ℝ) (A : Tree) :=
  ∀ᶠ w : ℝ × Tree in 𝓝 (r,A), K w.1 w.2

def rest (S : Frame p) (e : Law) (H F : Family) (x r : ℝ) (Y : Tree) :=
  ∀ᶠ w : ℝ × Tree in 𝓝 (r,Y),
    S.Slot H F w.1 w.2 ∧ p.admissible e H F x w.1 w.2

lemma attached_single {G : Family} (h : e.strict G x r A) :
    attached (e.charge G x) r A :=
  Law.nearby h continuousAt_fst.tendsto continuousAt_snd.tendsto

lemma mem_letter (h : attached K r A) (g : S.rest e H F x r Y) :
    (A,Y) ∈ atLetter (S.row e H F x K) r := by
  apply atLetter_mem
  have h₀ : Continuous (fun w : ℝ × Fork => (w.1,w.2.1)) := by fun_prop
  have h₁ : Continuous (fun w : ℝ × Fork => (w.1,w.2.2)) := by fun_prop
  filter_upwards [(h₀.tendsto (r,A,Y)).eventually h,(h₁.tendsto (r,A,Y)).eventually g]
    with w a b
  exact ⟨w.1,rfl,a,b⟩

variable [regime : Policy] (V : Prices)

def income (S : Frame p) (e : Law) (H F : Family) (x : ℝ) (K : ℝ → Tree → Prop) :=
  single V (S.row e H F x K)

lemma income_le (hh : Safe H) (hf : Safe F) {u v : ℝ} (hl : u ≤ v) (hu : v ≤ u+2) :
    (S.income V e H F x K).pay u v ≤ 2*V.val full*quote V (S.row e H F x K) := by
  apply single_price V hl hu (rep S.a) (rep_meas _)
  have sub {X : Tree} (h : X ∈ S.row e H F x K) : unpack X ∈ S.strip H F := by
    obtain ⟨t,ht,_,hs,_⟩ := h
    exact ⟨t,ht.symm,hs⟩
  rintro X Y Z ⟨a,b,c,d⟩
  exact S.compare hh hf ⟨sub a,sub b,sub c,show unpack X+unpack Z=unpack Y+unpack Y by
    simp only [unpack,Prod.mk_add_mk,← map_add,d]⟩

lemma receive {a b : ℝ} (ha : 0 ≤ a)
    (h : Offer V a (attached K r)) (g : Offer V b (S.rest e H F x r)) :
    a*b ≤ S.income V e H F x K r :=
  Offer.pay (atLetter_open _ _) ha h g (fun _ _ => mem_letter)

end Frame
end
end Shannon.Row

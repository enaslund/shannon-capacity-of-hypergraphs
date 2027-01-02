module

public import Shannon.Global
public import Mathlib.Tactic.FinCases

/-!
# The valuation on all weights

We first have prices for graphs with at least one positive letter.
An all-zero alphabet has price zero. Adding one isolated letter of
mass ε proves additivity at this boundary. We can then separate off
all letters of weight zero before applying the quotient theorem.
-/

@[expose] public section
noncomputable section
namespace Shannon
open scoped NNReal

namespace Weighted

def active (G : Weighted) := ∃ i, 0 < G.mass i

def atom (r : ℝ≥0) : Weighted := ⟨Unit, fun _ _ _ => True, fun _ => trivial, fun _ => r⟩

def support (G : Weighted) : Weighted where
  Letter := {x // 0 < G.mass x}
  H x y z := G.H x y z
  diag _ := G.diag _
  mass x := G.mass x

lemma inactive {G : Weighted} (h : ¬ G.active) (i : G.Letter) : G.mass i = 0 :=
  nonpos_iff_eq_zero.mp (not_lt.mp fun hi => h ⟨i, hi⟩)

lemma zero_rate (G : Weighted) : 0 ∈ G.rates := by
  refine ⟨1, by decide, Empty, inferInstance, (fun i : Empty => i.elim), ?_, ?_⟩
  · intro i; cases i
  · simp

end Weighted

open Tensor

namespace Tensor.Global
variable {T : Graph} (V : Global T) {X Y : Weighted}

open Classical in
def price (X : Weighted) : ℝ := if h : X.active then V.val ⟨X,h⟩ else 0

lemma at_active (h : X.active) : V.price X = V.val ⟨X,h⟩ := by
  rw [price, dite_eq_left h]

lemma at_zero (h : ¬ X.active) : V.price X = 0 := by rw [price, dite_eq_right h]

lemma nonneg (X : Weighted) : 0 ≤ V.price X := by
  unfold price
  split
  · exact (V.pos _).le
  · exact le_rfl

lemma upper (X : Weighted) : V.price X ≤ ∑ i, (X.mass i : ℝ) := by
  unfold price
  split
  · exact (V.bounds _).2
  · exact Finset.sum_nonneg fun _ _ => by positivity

lemma rate_le {r : ℝ} (hr : r ∈ X.rates) : r ≤ V.price X := by
  obtain ⟨n, hn, ι, f, w, hw, rfl⟩ := hr
  apply le_of_pow_le_pow_left₀ hn.ne' (V.nonneg X)
  rw [Real.rpow_inv_natCast_pow (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) hn.ne']
  by_cases h : X.active
  · rw [V.at_active h]
    exact V.code_bound ⟨X,h⟩ hn w hw
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simp [Weighted.inactive h, V.at_zero h, hn.ne']

lemma dominates (X : Weighted) : X.capacity ≤ V.price X :=
  csSup_le ⟨0, X.zero_rate⟩ fun _ => V.rate_le

/-- At the target, any strict positive lower estimate is witnessed by a code. -/
lemma exact_target : V.val T = T.val.capacity := by
  refine le_antisymm ?_ ((V.dominates T.val).trans_eq (V.at_active T.property))
  have hb : BddAbove T.val.rates := ⟨V.price _, fun _ => V.rate_le⟩
  have hn : 0 ≤ T.val.capacity := le_csSup hb T.val.zero_rate
  refine V.closed (P := fun v => v T ≤ T.val.capacity) ∅
    (isClosed_le (continuous_apply _) continuous_const) ?_
  rintro v ⟨n, X, t, A, rfl, _, he⟩
  rw [he, Slopes.Growth.Limit.value, A.target]
  by_contra! h
  obtain ⟨b, hb₁, hb₂⟩ := exists_between h
  have hpos := hn.trans_lt hb₁
  obtain ⟨m, hm, C, hC⟩ := rate_witness (positive X) (Slopes.e t) hpos hb₂
  have hr : C.mass ^ (m⁻¹ : ℝ) ∈ (X t).val.rates := by
    refine ⟨m, hm, C.Index, inferInstance, _, unpack_isCode C, ?_⟩
    unfold Code.mass
    simp only [weight_unpack]
    rfl
  apply hb₁.not_ge
  refine le_trans ?_ (le_csSup hb hr)
  apply le_of_pow_le_pow_left₀ hm.ne' (Real.rpow_nonneg C.mass_nonneg _)
  rw [Real.rpow_inv_natCast_pow C.mass_nonneg hm.ne']
  exact hC.le

lemma read (r : Weighted.Reading X Y) : V.price X ≤ V.price Y := by
  by_cases h : X.active
  · obtain ⟨i, hi⟩ := h
    rw [V.at_active ⟨i, hi⟩, V.at_active ⟨r.word i, by rwa [r.weights]⟩]
    exact V.transport _ _ r
  · rw [V.at_zero h]
    exact V.nonneg _

lemma mul (X Y : Weighted) : V.price (X.prod Y) = V.price X * V.price Y := by
  by_cases h : (X.prod Y).active
  · obtain ⟨⟨x, y⟩, hp⟩ := h
    change 0 < X.mass x * Y.mass y at hp
    rw [V.at_active ⟨(x, y), hp⟩, V.at_active ⟨x, pos_of_mul_pos_left hp (by positivity)⟩,
      V.at_active ⟨y, pos_of_mul_pos_right hp (by positivity)⟩]
    exact V.multiply _ _ _ rfl
  · rw [V.at_zero h]
    by_cases hX : X.active
    · have hY : ¬Y.active := fun ⟨y, hy⟩ =>
        h ⟨(hX.choose, y), mul_pos hX.choose_spec hy⟩
      rw [V.at_zero hY, mul_zero]
    · rw [V.at_zero hX, zero_mul]

private lemma add_active (h : X.active) (g : Y.active) :
    V.price (X.sum Y) = V.price X + V.price Y := by
  rw [V.at_active (X := X.sum Y) ⟨.inl h.choose, h.choose_spec⟩, V.at_active h, V.at_active g]
  exact V.additive _ _ _ rfl

private lemma swap (X Y : Weighted) : V.price (X.sum Y) ≤ V.price (Y.sum X) := by
  apply V.read
  refine ⟨Sum.swap, ?_, ?_⟩
  · intro i j k
    cases i <;> cases j <;> cases k <;> exact id
  · intro i
    cases i <;> rfl

private lemma add_zero_right (h : X.active) (g : ¬Y.active) :
    V.price (X.sum Y) = V.price X + V.price Y := by
  rw [V.at_zero g, add_zero]
  refine le_antisymm ?_ (V.read ⟨Sum.inl, fun _ _ _ => id, fun _ => rfl⟩)
  apply le_of_forall_pos_le_add
  intro ε hε
  let Z := Y.sum (Weighted.atom ε.toNNReal)
  have hz : Z.active := ⟨.inr (), Real.toNNReal_pos.mpr hε⟩
  have he : V.price Z ≤ ε := by
    refine (V.upper Z).trans ?_
    change (∑ i : Y.Letter ⊕ Unit, ((Sum.elim Y.mass (fun _ => ε.toNNReal) i : ℝ≥0) : ℝ)) ≤ ε
    simp [Fintype.sum_sum_type, Weighted.inactive g,
      Real.coe_toNNReal _ hε.le]
  refine le_trans ?_ (add_le_add le_rfl he)
  rw [← V.add_active h hz]
  apply V.read
  refine ⟨Sum.map id Sum.inl, ?_, ?_⟩
  · intro i j k
    cases i <;> cases j <;> cases k <;> exact id
  · intro i
    cases i <;> rfl

lemma add (X Y : Weighted) : V.price (X.sum Y) = V.price X + V.price Y := by
  by_cases h : X.active
  · by_cases g : Y.active
    · exact V.add_active h g
    · exact V.add_zero_right h g
  · by_cases g : Y.active
    · rw [(V.swap X Y).antisymm (V.swap Y X), V.add_zero_right g h, add_comm]
    · have he : ¬(X.sum Y).active := by
        rintro ⟨x|y, hx⟩
        · exact h ⟨x, hx⟩
        · exact g ⟨y, hx⟩
      rw [V.at_zero he, V.at_zero h, V.at_zero g, add_zero]

lemma delete (X : Weighted) : V.price X ≤ V.price X.support := by
  let Z := { X with mass := fun _ => 0 }
  have hz : ¬ Z.active := fun ⟨_, h⟩ => lt_irrefl _ h
  rw [← add_zero (V.price X.support), ← V.at_zero hz, ← V.add]
  let f : X.Letter → (X.support.sum Z).Letter := fun x =>
    if h : 0 < X.mass x then .inl ⟨x,h⟩ else .inr x
  refine V.read ⟨f, ?_, ?_⟩
  · intro i j k
    by_cases a : 0 < X.mass i <;> by_cases b : 0 < X.mass j <;> by_cases c : 0 < X.mass k <;>
      simp only [f, a, b, c, ↓reduceDIte] <;> first | exact id | exact False.elim
  · intro i
    by_cases h : 0 < X.mass i
    · rw [show f i = .inl ⟨i,h⟩ by simp [f,h]; rfl]; rfl
    · rw [show f i = .inr i by simp [f,h]; rfl]
      exact (nonpos_iff_eq_zero.mp (not_lt.mp h)).symm

lemma blocks {P Q : Weighted} {B : Q.Letter → Weighted}
    (D : Projection P Q B) (h : ∀ i, (Q.mass i : ℝ) ≤ V.price (B i)) :
    V.price Q ≤ V.price P := by
  by_cases hQ : Q.active
  case neg => rw [V.at_zero hQ]; exact V.nonneg P
  have act (i : Q.support.Letter) : (B i.val).active := by
    by_contra h'
    have := h i.val
    rw [V.at_zero h'] at this
    exact (show (0 : ℝ) < Q.mass i.val by exact_mod_cast i.property).not_ge this
  obtain ⟨i, hi⟩ := hQ
  obtain ⟨x, hx⟩ := act ⟨i, hi⟩
  have hP : P.active := ⟨D.map i x, by rw [D.weights]; exact hx⟩
  have ha : Q.support.active := ⟨⟨i, hi⟩, hi⟩
  refine (V.delete Q).trans ?_
  rw [V.at_active ha, V.at_active hP]
  apply V.quotient ⟨P, hP⟩ ⟨Q.support, ha⟩ (fun j => ⟨B j.val, act j⟩)
  · exact ⟨fun j => D.map j.val, fun a b c => D.projects a.val b.val c.val,
      fun j => D.within j.val, fun j => D.weights j.val⟩
  · exact fun j => (h j.val).trans_eq (V.at_active (act j))

def valuation : Valuation where
  val := V.price
  nonneg := V.nonneg
  upper := V.upper
  dominates := V.dominates
  multiply := V.mul
  additive := V.add
  quotient := V.blocks

end Tensor.Global

/-- One choice works for all finite weighted alphabets and is exact at G. -/
theorem valuation_exists (G : Weighted) : ∃ V : Valuation, V.val G = G.capacity := by
  by_cases h : G.active
  · obtain ⟨V⟩ := global_exists ⟨G,h⟩
    exact ⟨V.valuation, (V.at_active h).trans V.exact_target⟩
  · obtain ⟨V⟩ := global_exists ⟨Weighted.atom 1, (), zero_lt_one⟩
    refine ⟨V.valuation, le_antisymm ?_ (V.dominates G)⟩
    exact (V.at_zero h).trans_le (le_csSup ⟨V.price _, fun _ => V.rate_le⟩ G.zero_rate)

end Shannon

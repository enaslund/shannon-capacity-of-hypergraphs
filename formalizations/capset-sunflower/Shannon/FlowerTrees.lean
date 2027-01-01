module

public import Shannon.FlowerQuotient

@[expose] public section

/-!
# Quotient trees on projected labels

The lists at leaves are lists of possible labels. A single price may
thus stand for a full rectangle or a union of cells. A proof of each
tree depends only on the finite labels and can be reused with any
alphabet and any prices with the same projection.
-/

namespace Shannon.Flower.Trees
open Tensor Region
open Corners
open Target (S A)

structure Prices (τ : Type) where
  plus : τ → τ → τ
  sun : ℕ → τ → τ → τ
  tri : ℕ → τ → τ → τ → τ
  quad : ℕ → τ → τ → τ → τ → τ

variable {Ω : Graph}

structure Honest (V : Global Ω) (P : Prices ℝ) : Prop where
  plus (a b : ℝ) : 0 ≤ a → 0 ≤ b → 0 ≤ P.plus a b ∧ P.plus a b ≤ a + b
  sun (j : ℕ) (a b : ℝ) : 0 ≤ a → 0 ≤ b → 0 ≤ P.sun j a b ∧ P.sun j a b ≤ S V a b
  tri (j : ℕ) (a b c : ℝ) : 0 ≤ a → 0 ≤ b → 0 ≤ c →
    0 ≤ P.tri j a b c ∧ P.tri j a b c ≤ A V a b c
  quad (j : ℕ) (a b c d : ℝ) : 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
    0 ≤ P.quad j a b c d ∧ P.quad j a b c d ≤ K V a b c d

noncomputable def exactPrices (V : Global Ω) : Prices ℝ :=
  ⟨(· + ·), fun _ => S V, fun _ => A V, fun _ => K V⟩

theorem exact_honest (V : Global Ω) : Honest V (exactPrices V) :=
  ⟨fun _ _ h g => ⟨add_nonneg h g, le_rfl⟩,
   fun _ _ _ _ _ => ⟨Target.ordered.nonneg V _, le_rfl⟩,
   fun _ _ _ _ _ _ _ => ⟨Target.signed.nonneg V _, le_rfl⟩,
   fun _ _ _ _ _ _ _ _ _ => ⟨evenModel.nonneg V _, le_rfl⟩⟩

inductive Tree where
  | leaf (i : ℕ)
  | pair (sun : Bool) (j : ℕ) (a b : Tree)
  | tri (j : ℕ) (a b c : Tree)
  | quad (j : ℕ) (a b c d : Tree)
  deriving Inhabited

variable {α ι : Type} {D : Host α} {π : α → ι} {H : Weak ι} {V : Global Ω}

def Projects (D : Host α) (H : Weak ι) (π : α → ι) : Prop :=
  ∀ x y z, D.H x y z → H (π x) (π y) (π z)

def Covers (V : Global Ω) (D : Host α) (π : α → ι) (s : List ι) (a : ℝ) : Prop :=
  Can V D (fun x => π x ∈ s) a

theorem Covers.widen {s t : List ι} {a : ℝ} (h : Covers V D π s a)
    (e : ∀ i ∈ s, i ∈ t) : Covers V D π t a :=
  Can.weaken h (fun _ => e _)

theorem Covers.nonneg {s : List ι} {a : ℝ} (h : Covers V D π s a) : 0 ≤ a :=
  Can.nonneg h

def Checks {n : ℕ} (H : Weak ι) (R : Weak (Fin n)) (s : Fin n → List ι) : Prop :=
  ∀ i j k, ∀ x ∈ s i, ∀ y ∈ s j, ∀ z ∈ s k, H x y z → R i j k

instance {n : ℕ} (R : Weak (Fin n)) [∀ i j k, Decidable (H i j k)] [∀ i j k, Decidable (R i j k)]
    (s : Fin n → List ι) : Decidable (Checks H R s) := by
  unfold Checks
  infer_instance

private lemma joint {n : ℕ} {M : Model (Fin n)} {s : Fin n → List ι} {u : List ι}
    {w : Fin n → ℝ} (pr : Projects D H π) (h : Checks H M.H s)
    (inc : ∀ i, ∀ x ∈ s i, x ∈ u) (cost : ∀ i, Covers V D π (s i) (w i)) :
    Covers V D π u (M.price V w) :=
  Can.gate M (P := fun i x => π x ∈ s i) cost (fun i _ => inc i _)
    (fun i j k x y z hx hy hz h' => h i j k _ hx _ hy _ hz (pr x y z h'))

lemma plus_cover {s t : List ι} {a b : ℝ} (pr : Projects D H π)
    (h : Checks H (split false) ![s, t]) (ha : Covers V D π s a) (hb : Covers V D π t b) :
    Covers V D π (s++t) (a + b) := by
  rcases ha with e|ha
  · rw [e, zero_add]
    exact hb.widen fun _ => List.mem_append_right _
  rcases hb with e|hb
  · rw [e, add_zero]
    exact Covers.widen (Or.inr ha) fun _ => List.mem_append_left _
  refine Or.inr (Region.pair (s := false) ha hb
    (fun _ => List.mem_append_left _) (fun _ => List.mem_append_right _) ?_)
  intro i j k x y z hx hy hz hh
  refine h i j k _ ?_ _ ?_ _ ?_ (pr x y z hh)
  · fin_cases i <;> exact hx
  · fin_cases j <;> exact hy
  · fin_cases k <;> exact hz

lemma sun_cover {s t : List ι} {a b : ℝ} (pr : Projects D H π)
    (h : Checks H S2 ![s, t]) (ha : Covers V D π s a) (hb : Covers V D π t b) :
    Covers V D π (s++t) (S V a b) := by
  refine joint (M := Target.ordered) (w := ![a, b]) pr h ?_ ?_
  · intro i x hx
    fin_cases i
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ hx
  · intro i
    fin_cases i <;> assumption

lemma tri_cover {s t u : List ι} {a b c : ℝ} (pr : Projects D H π)
    (h : Checks H (Ak 2) ![s, t, u]) (ha : Covers V D π s a) (hb : Covers V D π t b)
    (hc : Covers V D π u c) : Covers V D π (s++t++u) (A V a b c) := by
  refine joint (M := Target.signed) (w := ![a, b, c]) pr h ?_ ?_
  · intro i x hx
    fin_cases i
    · exact List.mem_append_left _ (List.mem_append_left _ hx)
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
    · exact List.mem_append_right _ hx
  · intro i
    fin_cases i <;> assumption

lemma quad_cover {s t u v : List ι} {a b c d : ℝ} (pr : Projects D H π)
    (h : Checks H evenRel ![s, t, u, v]) (ha : Covers V D π s a) (hb : Covers V D π t b)
    (hc : Covers V D π u c) (hd : Covers V D π v d) :
    Covers V D π (s++t++u++v) (K V a b c d) := by
  refine joint (M := evenModel) (w := ![a, b, c, d]) pr h ?_ ?_
  · intro i x hx
    fin_cases i
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
    · exact List.mem_append_right _ hx
  · intro i
    fin_cases i <;> assumption

instance signedDecidable {n : ℕ} (i j k : Fin (n + 1)) : Decidable (Ak n i j k) := by
  unfold Ak
  infer_instance

instance (s : Bool) (i j k : Fin 2) : Decidable (split s i j k) := by
  unfold split S2
  infer_instance

namespace Tree
variable {τ : Type} (S : ℕ → List ι) (R : Weak ι)

def run (P : Prices τ) (w : ℕ → τ) : Tree → τ
  | leaf i => w i
  | pair s j a b =>
    (if s then P.sun j else P.plus) (a.run P w) (b.run P w)
  | tri j a b c => P.tri j (a.run P w) (b.run P w) (c.run P w)
  | quad j a b c d => P.quad j (a.run P w) (b.run P w) (c.run P w) (d.run P w)

def labels : Tree → List ι
  | leaf i => S i
  | pair _ _ a b => a.labels ++ b.labels
  | tri _ a b c => a.labels ++ b.labels ++ c.labels
  | quad _ a b c d => a.labels ++ b.labels ++ c.labels ++ d.labels

variable [∀ i j k, Decidable (R i j k)]

def check : Tree → Bool
  | leaf _ => true
  | pair s _ a b => a.check && b.check &&
    decide (Checks R (split s) ![a.labels S, b.labels S])
  | tri _ a b c => a.check && b.check && c.check &&
    decide (Checks R (Ak 2) ![a.labels S, b.labels S, c.labels S])
  | quad _ a b c d => a.check && b.check && c.check && d.check &&
    decide (Checks R evenRel ![a.labels S, b.labels S, c.labels S, d.labels S])

theorem sound {P : Prices ℝ} {w : ℕ → ℝ} (hp : Honest V P) (pr : Projects D R π)
    (hl : ∀ i, Covers V D π (S i) (w i)) (t : Tree) (h : t.check S R = true) :
    Covers V D π (t.labels S) (t.run P w) := by
  induction t with
  | leaf i => exact hl i
  | pair s j a b ha hb =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    have A := ha h.1.1
    have B := hb h.1.2
    rw [labels, run]
    cases s
    · have e := hp.plus _ _ A.nonneg B.nonneg
      exact Can.le (plus_cover pr h.2 A B) e.1 e.2
    · have e := hp.sun j _ _ A.nonneg B.nonneg
      exact Can.le (sun_cover pr h.2 A B) e.1 e.2
  | tri j a b c ha hb hc =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    have A := ha h.1.1.1
    have B := hb h.1.1.2
    have C := hc h.1.2
    have e := hp.tri j _ _ _ A.nonneg B.nonneg C.nonneg
    rw [labels, run]
    exact Can.le (tri_cover pr h.2 A B C) e.1 e.2
  | quad j a b c d ha hb hc hd =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    have A := ha h.1.1.1.1
    have B := hb h.1.1.1.2
    have C := hc h.1.1.2
    have D' := hd h.1.2
    have e := hp.quad j _ _ _ _ A.nonneg B.nonneg C.nonneg D'.nonneg
    rw [labels, run]
    exact Can.le (quad_cover pr h.2 A B C D') e.1 e.2

end Tree
end Shannon.Flower.Trees

/-!
## Products of regions and cost bounds

We distinguish upper bounds on whole alphabets from the lower estimates
carried by particular subsets. A realization of the cost supplies a
physical graph that simultaneously bounds every subset.
-/

noncomputable section
namespace Shannon.Flower.Trees

open Tensor Region
open Corners
open Target (S A)
open scoped NNReal

variable {Ω : Graph}

variable {α β ι κ : Type} {D : Host α} {E : Host β} {V : Global Ω}
  {a b : ℝ} {H : Weak ι} {J : Weak κ}

def Costs (V : Global Ω) (D : Host α) (r : ℝ) : Prop :=
  ∃ G : Graph, V.val G ≤ r ∧ ∃ f : α → G.val.Letter,
    (∀ x y z, G.val.H (f x) (f y) (f z) → D.H x y z) ∧
    ∀ x, (G.val.mass (f x) : ℝ) = D.w x

lemma Costs.bound {p : α → Prop} (h : Costs V D a) (k : Can V D p b) : b ≤ a := by
  obtain ⟨G, hG, f, rel, wt⟩ := h
  exact (k.bound G f (fun x y z _ _ _ => rel x y z) (fun x _ => wt x)).trans hG

lemma Costs.map (h : Costs V D a) (f : β → α)
    (rel : ∀ x y z, D.H (f x) (f y) (f z) → E.H x y z)
    (wt : ∀ x, D.w (f x) = E.w x) : Costs V E a := by
  obtain ⟨G, hG, g, lift, w⟩ := h
  exact ⟨G, hG, g ∘ f, fun _ _ _ e => rel _ _ _ (lift _ _ _ e), fun x => (w _).trans (wt x)⟩

def together (H : Weak ι) (J : Weak κ) : Weak (ι × κ) :=
  fun x y z => H x.1 y.1 z.1 ∧ J x.2 y.2 z.2

instance [∀ i j k, Decidable (H i j k)] [∀ i j k, Decidable (J i j k)]
    (x y z : ι × κ) : Decidable (together H J x y z) := by unfold together; infer_instance

def cross (D : Host α) (E : Host β) : Host (α × β) :=
  ⟨together D.H E.H, fun x => D.w x.1 * E.w x.2⟩

lemma Costs.cross (hd : Costs V D a) (he : Costs V E b) :
    Costs V (Trees.cross D E) (a * b) := by
  obtain ⟨G, hG, f, r, w⟩ := hd
  obtain ⟨U, hU, g, s, v⟩ := he
  let X := Signed.product G U
  refine ⟨X, ?_, fun x => (f x.1, g x.2), fun _ _ _ k => ⟨r _ _ _ k.1, s _ _ _ k.2⟩, ?_⟩
  · rw [V.multiply G U X rfl]
    exact mul_le_mul hG hU (V.pos _).le ((V.pos _).le.trans hG)
  · intro x
    change ((G.val.mass _ * U.val.mass _ : ℝ≥0) : ℝ) = D.w _ * E.w _
    rw [NNReal.coe_mul, w, v]

def ground (M : Model ι) (w : ι → ℝ) : Host ι := ⟨M.H, w⟩

lemma ground_cost [Fintype ι] (V : Global Ω) (M : Model ι) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hp : ∃ i, 0 < w i) :
    Costs V (ground M w) (M.price V w) := by
  rw [M.eq V hp]
  exact ⟨M.graph w hp, le_rfl, id, fun _ _ _ h => h, fun i => Real.coe_toNNReal _ (hw i)⟩

def Nonneg {ι : Type} (w : ι → ℝ) := ∀ i, 0 ≤ w i

end Shannon.Flower.Trees

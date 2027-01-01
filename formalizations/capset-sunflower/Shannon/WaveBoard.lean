module

public import Shannon.RegionTensor
public import Shannon.RegionNode

@[expose] public section

/-!
# Boards for signed comparisons

Scaling the two arguments scales the ordered comparison. For a signed
comparison, an estimate with equal arms gives a line for arbitrary
arm weights by averaging.
-/

noncomputable section
namespace Shannon.Axial.Wave
open Tensor Target

variable {T : Graph} {V : Global T}

lemma scale (V : Global T) {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    S V (r * a) (r * b) = r * S V a b := by
  rw [S, S, ← ordered.scale V _ hr]
  congr 1
  funext i
  fin_cases i <;> rfl

variable {W : Global cap}

theorem equalArms {d : ℝ} (e : ∀ {a h : ℝ}, 0 < a → 0 < h → d * a + h ≤ A W a h h) :
    Line W d 0 := by
  refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
  intro a b c ha hb hc
  have hh : 0 < (b + c) / 2 := by positivity
  have m := A_mix W a b c c b (1 / 2) (1 / 2) ha.le hb.le hc.le hc.le hb.le
    (by norm_num) (by norm_num) (by norm_num)
  rw [A_swap W a c b, show 1 / 2 * b + 1 / 2 * c = (b + c) / 2 by ring,
      show 1 / 2 * c + 1 / 2 * b = (b + c) / 2 by ring] at m
  linarith only [m, e ha hh]

end Shannon.Axial.Wave

/-!
## Inserting ordered positions and trits in signed supports

Compress a word to its sign and the mask of doubled letters. A trit
has two doubled lifts 0 and 1, with singleton 2. In a weak reading
through the center the other two masks and signs agree. This remains
true after each insertion. We may therefore place an extra copy of
the center on a new doubled letter whenever the two sets of compressed
words are disjoint and neither already contains the center.
-/

namespace Shannon.Axial.Wave
open Tensor Target Region
open scoped NNReal

variable {α β γ δ : Type} {a b c d : ℝ} {V : Global cap}

abbrev Bit := Fin 2

/-- For masks we use 1 for a doubled letter and 0 for a singleton. -/
structure Position (α : Type) where
  host : Host α
  key : α → Bit
  single : α
  zero : key single = 0
  unit : host.w single = 1
  project : ∀ x y z, host.H x y z → (key x).val + (key y).val + (key z).val ≠ 1

def orderedPos (v : ℝ) : Position Bit :=
  ⟨⟨S2, ![v, 1]⟩, ![1, 0], 1, rfl, rfl, by dsimp only [S2]; decide⟩

def trit : Position (Fin 3) :=
  ⟨⟨C3, fun _ => 1⟩, ![1, 1, 0], 2, rfl, rfl, by unfold C3; decide⟩

structure Board (α β : Type) [Zero β] (c : ℝ) where
  host : Host α
  key : α → β
  origin : α
  zero : key origin = 0
  weight : host.w origin = c
  diag : ∀ x, host.H x x x
  rigid : ∀ x y z, host.H x y z → (key x = 0 → key y = key z) ∧
    (key y = 0 → key z = key x) ∧ (key z = 0 → key x = key y)

namespace Board
variable [Zero β]

def start (c h : ℝ) : Board (Fin 3) (Fin 3) c :=
  ⟨⟨Ak 2, ![c, h, h]⟩, id, 0, rfl, rfl, Ak_diag _, by dsimp only [Ak]; decide⟩

def up (B : Board α β c) (J : Position γ) (diag : ∀ i, J.host.H i i i) :
    Board (γ × α) (Bit × β) c where
  host := prod J.host B.host
  key x := (J.key x.1, B.key x.2)
  origin := (J.single, B.origin)
  zero := Prod.ext J.zero B.zero
  weight := by simp [prod, J.unit, B.weight]
  diag x := ⟨diag _, B.diag _⟩
  rigid := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ ⟨t, h⟩
    have f : ∀ i j k : Bit, i.val + j.val + k.val ≠ 1 →
        (i = 0 → j = k) ∧ (j = 0 → k = i) ∧ (k = 0 → i = j) := by decide
    obtain ⟨u, v, w⟩ := f _ _ _ (J.project _ _ _ t)
    obtain ⟨r, s, t⟩ := B.rigid _ _ _ h
    exact ⟨fun e => Prod.ext (u (congrArg Prod.fst e)) (r (congrArg Prod.snd e)),
      fun e => Prod.ext (v (congrArg Prod.fst e)) (s (congrArg Prod.snd e)),
      fun e => Prod.ext (w (congrArg Prod.fst e)) (t (congrArg Prod.snd e))⟩

abbrev bit (B : Board α β c) (v : ℝ) := B.up (orderedPos v) ordered.diag
abbrev tri (B : Board α β c) := B.up trit C3_diag

def Earn (B : Board α β c) (V : Global cap) (p : β → Bool) (r : ℝ) : Prop :=
  Has V B.host (fun x => p (B.key x)) r

variable {B : Board α β c} {p q : β → Bool}

lemma Earn.pos (A : B.Earn V p a) : 0 < a := Has.pos A

def switch (p : Bit × Bit × β → Bool) (x : Bit × Bit × β) :=
  p (x.2.1, x.1, x.2.2)

lemma Earn.swap {I : Position γ} {J : Position δ} {hI hJ} {p : Bit × Bit × β → Bool}
    (A : ((B.up I hI).up J hJ).Earn V p a) :
    ((B.up J hJ).up I hI).Earn V (switch p) a := by
  refine Has.embed A (fun x => (x.2.1, x.1, x.2.2)) (fun _ h => h)
    (fun _ _ _ _ _ _ h => ⟨h.2.1, h.1, h.2.2⟩) ?_
  intro x _
  exact mul_left_comm _ _ _

def unite (p q : β → Bool) (x : Bit × β) := if x.1 = 1 then p x.2 else q x.2

def attach [DecidableEq β] (p q : β → Bool) (x : Bit × β) :=
  if x.1 = 1 then p x.2 || decide (x.2 = 0) else q x.2

def Separated (p q : β → Bool) : Prop :=
  p 0 = false ∧ q 0 = false ∧ ∀ x, p x → ¬ q x

instance [Fintype β] (p q : β → Bool) : Decidable (Separated p q) := by
  unfold Separated
  infer_instance

lemma Earn.ordered (L : B.Earn V p a) (R : B.Earn V q b) {v : ℝ} (hv : 0 < v) :
    (B.bit v).Earn V (unite p q) (S V (v * a) b) := by
  let J := orderedPos v
  have f : Has V J.host (fun x => x = 0) v := point (x := 0) rfl hv rfl
  have g : Has V J.host (fun x => x = 1) 1 := point (x := 1) rfl one_pos rfl
  have s := g.product R
  rw [one_mul] at s
  rw [ordered_value V _ _ R.pos]
  refine pair (s := true) (f.product L) s ?_ ?_ ?_
  · rintro ⟨_, x⟩ ⟨rfl, hx⟩
    exact hx
  · rintro ⟨_, x⟩ ⟨rfl, hx⟩
    exact hx
  intro i j k x y z hx hy hz e
  have digit (i : Bit) (x : Bit × α)
      (h : ![fun x => x.1 = 0 ∧ p (B.key x.2), fun x => x.1 = 1 ∧ q (B.key x.2)] i x) :
      x.1 = i := by fin_cases i <;> exact h.1
  rw [← digit _ _ hx, ← digit _ _ hy, ← digit _ _ hz]
  exact e.1

lemma Earn.ternary (L : B.Earn V p a) (R : B.Earn V q b) :
    B.tri.Earn V (unite p q) (K V a a b) := by
  let f (i : Fin 3) (x : Fin 3 × α) :=
    x.1 = i ∧ unite p q (B.tri.key x)
  have g (i : Fin 3) : Has V trit.host (fun x => x = i) 1 := point (x := i) rfl one_pos rfl
  have h (i : Fin 3) : Has V B.tri.host (f i) (![a, a, b] i) := by
    fin_cases i
    · have u := (g 0).product L
      rw [one_mul] at u
      refine u.weaken ?_
      rintro ⟨_, x⟩ ⟨rfl, e⟩
      exact ⟨rfl, e⟩
    · have u := (g 1).product L
      rw [one_mul] at u
      refine u.weaken ?_
      rintro ⟨_, x⟩ ⟨rfl, e⟩
      exact ⟨rfl, e⟩
    · have u := (g 2).product R
      rw [one_mul] at u
      refine u.weaken ?_
      rintro ⟨_, x⟩ ⟨rfl, e⟩
      exact ⟨rfl, e⟩
  refine combine _ B.tri.diag Target.ternary h (fun _ _ u => u.2) ?_
  intro i j k x y z hx hy hz e
  rw [← hx.1, ← hy.1, ← hz.1]
  exact e.1

private def role (p q : β → Bool) (i : Fin 3) (x : β) : Prop :=
  ![p x = true, q x = true, x = 0] i

private lemma separate (h : Separated p q) {i j : Fin 3} {x y : β}
    (u : role p q i x) (v : role p q j y) (e : x = y) : i = j := by
  subst y
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals simp [role] at u v
  · exact (h.2.2 _ u v).elim
  · simp [v, h.1] at u
  · exact (h.2.2 _ v u).elim
  · simp [v, h.2.1] at u
  · simp [u, h.1] at v
  · simp [u, h.2.1] at v

private def mask (i : Fin 3) : Bit := ![1, 0, 1] i

private def parts (B : Board α β c) (J : Position γ) (p q : β → Bool)
    (h : Separated p q) : Pattern (prod J.host B.host) (Fin 3) where
  part i x := J.key x.1 = mask i ∧ role p q i (B.key x.2)
  reads i j k := decide ((mask i).val + (mask j).val + (mask k).val ≠ 1 ∧
    (i = 2 → j = k) ∧ (j = 2 → k = i) ∧ (k = 2 → i = j))
  test := by
    intro i j k x y z u v w e
    obtain ⟨f, g, r⟩ := B.rigid _ _ _ e.2
    refine decide_eq_true ⟨?_, ?_, ?_, ?_⟩
    · rw [← u.1, ← v.1, ← w.1]
      exact J.project _ _ _ e.1
    · rintro rfl
      exact separate h v.2 w.2 (f u.2)
    · rintro rfl
      exact separate h w.2 u.2 (g v.2)
    · rintro rfl
      exact separate h u.2 v.2 (r w.2)

variable [DecidableEq β]

private lemma insertion {J : Position γ} {diag : ∀ i, J.host.H i i i}
    (h : Separated p q) (hc : 0 < c) (D : Has V J.host (fun x => J.key x = 1) d)
    (L : B.Earn V p a) (R : B.Earn V q b) :
    (B.up J diag).Earn V (attach p q) (S V (d * a) (b + d * c)) := by
  let F := parts B J p q h
  have centre : Has V B.host (fun x => B.key x = 0) c :=
    point B.zero hc B.weight
  have single : Has V J.host (fun x => J.key x = 0) 1 :=
    point J.zero one_pos J.unit
  have right := single.product R
  rw [one_mul] at right
  have l := F.leaf 0 (D.product L)
  have r := F.leaf 1 right
  have m := F.leaf 2 (D.product centre)
  refine Has.weaken (l.join (r.join m false rfl) true rfl) ?_
  rintro ⟨t, x⟩ ⟨i, _, hi⟩
  change J.key t = mask i ∧ role p q i (B.key x) at hi
  change attach p q (J.key t, B.key x) = true
  rw [hi.1]
  fin_cases i
  · have e : p (B.key x) := hi.2
    simp [attach, mask, e]
  · exact hi.2
  · have e : B.key x = 0 := hi.2
    simp [attach, mask, e]

lemma Earn.insertBit (L : B.Earn V p a) (R : B.Earn V q b)
    (h : Separated p q) (hc : 0 < c) {v : ℝ} (hv : 0 < v) :
    (B.bit v).Earn V (attach p q) (S V (v * a) (b + v * c)) :=
  insertion h hc (point (x := 0) rfl hv rfl) L R

private lemma doubles (V : Global cap) : Has V trit.host (fun x => trit.key x = 1) 2 := by
  have single (i : Fin 3) : Has V trit.host (fun x => x = i) 1 :=
    point (x := i) rfl one_pos rfl
  rw [show (2 : ℝ) = 1 + 1 by norm_num]
  refine pair (s := false) (single 0) (single 1) (by rintro _ rfl; rfl)
    (by rintro _ rfl; rfl) ?_
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [split, trit, C3] <;> decide

lemma Earn.insertTrit (L : B.Earn V p a) (R : B.Earn V q b)
    (h : Separated p q) (hc : 0 < c) :
    B.tri.Earn V (attach p q) (S V (2 * a) (b + 2 * c)) :=
  insertion h hc (doubles V) L R

end Board

/-- The actual graph charged for a host. -/
structure Cost (D : Host α) (V : Global cap) (r : ℝ) where
  G : Graph
  price : V.val G = r
  f : α → G.val.Letter
  rel : ∀ i j k, G.val.H (f i) (f j) (f k) → D.H i j k
  wt : ∀ i, (G.val.mass (f i) : ℝ) = D.w i

namespace Cost
variable {D : Host α} {E : Host γ}

def product (X : Cost D V a) (Y : Cost E V b) : Cost (prod D E) V (a * b) where
  G := Signed.product X.G Y.G
  price := by rw [V.multiply X.G Y.G _ rfl, X.price, Y.price]
  f i := (X.f i.1, Y.f i.2)
  rel _ _ _ e := ⟨X.rel _ _ _ e.1, Y.rel _ _ _ e.2⟩
  wt i := by
    change ((X.G.val.mass (X.f i.1) * Y.G.val.mass (Y.f i.2) : ℝ≥0) : ℝ) =
      D.w i.1 * E.w i.2
    rw [NNReal.coe_mul, X.wt, Y.wt]

def sign (V : Global cap) (hc : 0 < c) (hh : 0 < a) :
    Cost (Board.start c a).host V (A V c a a) where
  G := signed.graph ![c, a, a] ⟨0, hc⟩
  price := (signed.eq V ⟨0, hc⟩).symm
  f := id
  rel _ _ _ h := h
  wt i := Real.coe_toNNReal _ (show 0 ≤ ![c, a, a] i by fin_cases i <;> simp [hc.le, hh.le])

def ordered (x : Contact V) : Cost (orderedPos x.v).host V (1 / x.y) where
  G := Target.ordered.graph ![x.v, 1] ⟨0, x.vp⟩
  price := (Target.ordered.eq V ⟨0, x.vp⟩).symm.trans x.value
  f := id
  rel _ _ _ h := h
  wt i := Real.coe_toNNReal _ (show 0 ≤ ![x.v, 1] i by fin_cases i <;> simp [x.vp.le])

def ternary (V : Global cap) : Cost trit.host V (capacity C3) where
  G := cap
  price := exact_cap V
  f := id
  rel _ _ _ h := h
  wt i := by fin_cases i <;> simp [cap, Model.graph, trit]

lemma bound [Zero β] {B : Board α β c} {p : β → Bool}
    (X : Cost B.host V b) (A : B.Earn V p a) : a ≤ b :=
  (Has.bound A X.G X.f (fun i j k _ _ _ => X.rel i j k) (fun i _ => X.wt i)).trans_eq X.price

end Cost
end Shannon.Axial.Wave

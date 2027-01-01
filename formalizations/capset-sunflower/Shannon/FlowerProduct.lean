module

public import Shannon.FlowerInserts

@[expose] public section

/-!
# The cost and the lower estimate of a product

The product of the individual costs is an upper bound on every family
supported on the specified positions. Outside that range the family
is blank. We check the geometry once and may then pay for any number
of instantiations of that layout at different contacts.
-/

namespace Shannon.Flower.Wide.Product
open Parity Target Tensor Region Trees Shannon.Flower.Stream

variable {b : Book} {p : Plan} {M : Panel b} {q : Shape}

private noncomputable def initial (D : Space q) (n : ℕ) : Host Word :=
  ⟨fun x y z => ∀ i < n, relation (q i) (x i) (y i) (z i),
    fun x => ∏ i ∈ Finset.range n, D.mass i (x i)⟩

private theorem upper {D : Space q} {u : ℕ → ℝ}
    (cost : ∀ i < D.size, Costs M.V (⟨relation (q i), D.mass i⟩ : Host (Fin 4)) (u i))
    (a : Family) (h : (a.info q).live < 2 ^ D.size)
    (x : ℝ) (e : Can M.V D.host a.Has x) : x ≤ ∏ i ∈ Finset.range D.size, u i := by
  have pr (n) (hn : n ≤ D.size) : Costs M.V (initial D n) (∏ i ∈ Finset.range n, u i) := by
    induction n with
    | zero =>
      exact ⟨Binary.atom 1 one_pos, by simp [Binary.atom_price],
        fun _ => (), fun _ _ _ _ _ h => False.elim (Nat.not_lt_zero _ h),
        fun _ => by simp [initial, Binary.atom, Weighted.atom]⟩
    | succ n ih =>
      rw [Finset.prod_range_succ]
      refine ((ih (by omega)).cross (cost n hn)).map (fun y => (y, y n)) ?_ ?_
      · intro x y z k i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
        · exact k.1 i hi
        · exact k.2
      · intro y
        exact (Finset.prod_range_succ (fun i => D.mass i (y i)) n).symm
  obtain ⟨G, hG, f, r, w⟩ := pr D.size le_rfl
  refine (e.bound G f ?_ (fun _ _ => w _)).trans hG
  intro x y z hx hy hz g i
  by_cases hi : i < D.size
  · exact r _ _ _ g i hi
  have hi' := Nat.testBit_eq_false_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide)
    (le_of_not_gt hi)))
  have zero (x) (hx : a.Has x) : x i = 0 := by
    by_contra d
    exact Bool.false_ne_true (hi'.symm.trans ((Family.facts q hx i).1 d))
  rw [zero _ hx, zero _ hy, zero _ hz]
  exact (q i).model.diag _

def repay (f : ℕ → Site) : ℕ → Quote
  | 0 => 1
  | n + 1 => repay f n * (f n).refund

def positions (b : Book) (c : ℕ) := fun i => select b (word 13 c i)

def prices (b : Book) (p : Plan) (use : Bool) (c : ℕ) : Prices :=
  ⟨fun i => (positions b c i).value, Insert.price b use, repay (positions b c) p.size⟩

def matchesPlan (b : Book) (p : Plan) (use : Bool) (c : ℕ) : Prop :=
  (∀ i ∈ List.range p.size, (positions b c i).kind = p.shape i) ∧
  (use = true → 9 ≤ p.size ∧ ∀ i ∈ List.range 9, 3 ≤ i → word 13 c i = 0)

instance (b p use c) : Decidable (matchesPlan b p use c) := by unfold matchesPlan; infer_instance

private theorem ready (M : Panel b) {use : Bool} {c : ℕ}
    (hp : p.blocks = Insert.blocks use) (h : matchesPlan b p use c) :
    ∃ D r, Ready M (p := p) D (prices b p use c) r := by
  choose w u he using fun i => select_ok M (word 13 c i)
  let D : Space p.shape := ⟨p.size, w, fun i => (he i).1.1⟩
  have e (i) := (he i).1.2
  have hz : use = true → Insert.Ordinary D := by
    intro g i l r
    have k := h.2 g
    have z := k.2 i (List.mem_range.mpr r) l
    refine ⟨?_, (he i).2 z⟩
    rw [← h.1 i (List.mem_range.mpr (r.trans_le k.1)), positions, z]
    rfl
  have pos (i) := (e i).2.1
  refine ⟨D, ∏ i ∈ Finset.range p.size, u i, ?_, Insert.paid hz hp, ?_,
    Finset.prod_pos (fun i _ => pos i), upper (M := M) (D := D) (u := u) ?_⟩
  · intro i hi d
    exact Pays.single hi ((e i).1 d)
  · change M.L (repay (positions b c) p.size) _
    generalize p.size = n
    induction n with
    | zero => rw [Finset.range_zero, Finset.prod_empty, inv_one]; exact M.one
    | succ n ih =>
      rw [repay, Finset.prod_range_succ, mul_inv]
      exact ih.mul (e n).2.2.1
  · intro i hi
    rw [← h.1 i (List.mem_range.mpr hi)]
    exact (e i).2.2.2

structure Row where
  sites : ℕ
  weight : ℕ
  data : List ℕ

/-- A product layout bundles its list of instructions with the exclusion proof.
If `cube` is set, the program may also use the binary cube on positions 3 to 8. -/
structure Layout where
  size : ℕ
  tags : ℕ
  cube : Bool
  program : List ℕ
  valid : Plan.check ⟨size, tags, Insert.blocks cube, program⟩ = true

def Layout.plan (p : Layout) : Plan :=
  ⟨p.size, p.tags, Insert.blocks p.cube, p.program⟩

def row (b : Book) (p : Layout) (a : Row) :=
  if matchesPlan b p.plan p.cube a.sites then
    evaluate b p.plan (prices b p.plan p.cube a.sites) a.weight a.data
  else .zero

lemma row_ok (b : Book) (p : Layout) (a : Row) : Checked b (row b p a) := by
  intro M m
  unfold row
  split
  next g =>
    obtain ⟨D, r, e⟩ := ready M rfl g
    exact evaluate_ok e m p.valid _ _
  · exact Bill.sound_zero

def rows (b : Book) (p : Layout) : List Row → Bill
  | [] => .zero
  | a :: l => (row b p a).add (rows b p l)

theorem rows_ok (b : Book) (p : Layout) (l : List Row) : Checked b (rows b p l) := by
  induction l with
  | nil => exact fun _ _ => Bill.sound_zero
  | cons a _ ih => exact Checked.plus (row_ok _ _ _) ih

end Shannon.Flower.Wide.Product

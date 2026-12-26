module

public import Shannon.Weave
public import Shannon.Read

@[expose] public section

/-! Checking a signed projection given as a list of references to earlier blocks. -/
namespace Shannon.Weave
open Ledger Schedule
open Tensor (Global Graph)

structure Block where
  coords : Finset ℕ
  bits : ℕ
  price : Expr

structure Op where
  pos : ℕ
  left : ℕ
  right : ℕ
  share : ℕ
  gate : ℕ

def op (s : String) : Op :=
  match fields s with
  | [j,l,r,u,p] => ⟨j,l,r,u,p⟩
  | _ => ⟨0,0,0,0,0⟩

def first (I : Seed) : Block := ⟨∅,2,I.left⟩
def second (I : Seed) : Block := ⟨∅,4,I.right⟩

def next (I : Seed) (f : ℕ → Expr) (l r : Block) (j u p : ℕ) : Block :=
  if j < 16 ∧ j ∉ l.coords ∧ l.coords = r.coords then
    let a := add (f j) l.price
    if u ≠ 0 ∧ l.bits &&& r.bits = 0 then
      let b := mixture (min u (10^12)) (add (f j) I.center) r.price
      ⟨insert j l.coords,extend j l.bits r.bits true,gate p a b⟩
    else ⟨insert j l.coords,extend j l.bits r.bits false,gate p a r.price⟩
  else first I

abbrev Table := Array Block

def get (I : Seed) (s : Table) (j : ℕ) := s[j]?.getD (first I)

def run (I : Seed) (f : ℕ → Expr) (ops : List Op) : Block :=
  let s := ops.foldl (fun t o => t.push
    (next I f (get I t o.left) (get I t o.right) o.pos o.share o.gate)) #[first I,second I]
  get I s (s.size-1)

variable {α : Type} {T : Graph} {V : Global T} {h x : ℝ → ℝ} {φ : ℕ → ℝ}
    {B : Base α} {i : α} {v : ℕ → ℝ} {I : Seed} {f : ℕ → Expr}

def Valid (V : Global T) (φ : ℕ → ℝ) (B : Base α) (v : ℕ → ℝ) (u : Block) : Prop :=
  ∃ r, Region.Has V (B.host v) (inside B u.coords u.bits) r ∧ Est φ u.price r

private lemma start {e : Expr} {r : ℝ} {m : Fin 3} (hn : m ≠ 0)
    (a : B.Arm v V ∅ none m r) (b : Est φ e r) :
    Valid V φ B v ⟨∅,2^m.val,e⟩ := by
  refine ⟨r,a.weaken ?_,b⟩
  intro y hy
  have hz : y.2 = ∅ := Finset.subset_empty.mp hy.1
  have hm : B.role y.1 = m := by
    have q := hy.2
    simpa [Orders.ordinary,Base.cell,hz] using q
  refine ⟨hy.1,?_,?_⟩
  · simp [Base.cell,Orders.centre,hm,hn]
  · simp [index,Base.cell,hz,hm]

private theorem first_ok (R : Ready V φ B i v I) : Valid V φ B v (first I) := by
  obtain ⟨_,ha,hb⟩ := R.first
  exact start (m := 1) (by decide) ha hb

private theorem next_ok (G : Good V h x φ) (R : Ready V φ B i v I)
    (F : ∀ j, Est φ (f j) (v j)) {l r : Block}
    (hl : Valid V φ B v l) (hr : Valid V φ B v r) (j u p : ℕ) :
    Valid V φ B v (next I f l r j u p) := by
  obtain ⟨a,A,ea⟩ := hl
  obtain ⟨b,C,eb⟩ := hr
  unfold next
  split
  next h =>
    rw [← h.2.2] at C
    dsimp only
    split
    next d =>
      exact ⟨_,withCenter h.2.1 (F j).1 d.2 A C i (R.wt i) R.center,
        Est.gate G p ((F j).mul ea) (Est.mix G.zero u ((F j).mul R.est) eb)⟩
    exact ⟨_,plain h.2.1 (F j).1 A C, Est.gate G p ((F j).mul ea) eb⟩
  exact first_ok R

theorem run_ok (G : Good V h x φ) (R : Ready V φ B i v I)
    (F : ∀ j, Est φ (f j) (v j)) (ops : List Op) : Valid V φ B v (run I f ops) := by
  have get_ok (s : Table) (hs : ∀ r ∈ s, Valid V φ B v r) (j : ℕ) :
      Valid V φ B v (get I s j) := by
    unfold get
    cases e : s[j]? with
    | none => exact first_ok R
    | some r => exact hs _ (Array.mem_of_getElem? e)
  unfold run
  dsimp only
  apply get_ok
  generalize ht : #[first I,second I] = init
  have valid : ∀ r ∈ init, Valid V φ B v r := by
    rw [← ht]
    intro r hr
    simp at hr
    rcases hr with rfl | rfl
    · exact first_ok R
    · obtain ⟨_,ha,hb⟩ := R.second
      exact start (m := 2) (by decide) ha hb
  clear ht
  induction ops generalizing init with
  | nil => exact valid
  | cons o os ih =>
    apply ih
    intro r hr
    rcases Array.mem_push.mp hr with hr | rfl
    · exact valid _ hr
    exact next_ok G R F (get_ok init valid _) (get_ok init valid _) _ _ _

structure Plan where
  ids : Array ℕ
  ops : List Op

def read (l : Ledger.Line) : Plan := ⟨(fields l.left).toArray,(l.right.splitOn "|").map op⟩

def Plan.factor (p : Plan) (j : ℕ) := localFactor (p.ids[j]?.getD 0)

def bill (p : Plan) (I : Seed) (payment : Expr) : Expr :=
  let r := run I (fun j => (p.factor j).ratio) p.ops
  if r.coords = Finset.range p.ids.size then
    add r.price (scale (-1) (add (cost p.factor p.ids.size) payment))
  else []

theorem bill_ok [Fintype α] [Nonempty α] (G : Good V h x φ) (p : Plan)
    (R : ∀ v, Ready V φ B i v I) {payment : Expr} {y : ℝ} (price : B.M.price V B.w ≤ y)
    (pay : rightBound y ≤ value φ payment) : value φ (bill p I payment) ≤ 0 := by
  choose v hv using fun (j : ℕ) => localFactor_ok G (p.ids[j]?.getD 0)
  let f := fun j => (p.factor j).ratio
  have F (j) : Priced V φ (p.factor j) (v j) := hv j
  obtain ⟨a,H,E⟩ := run_ok G (R v) (f := f) (fun j => (F j).1) p.ops
  have A := bound (fun j => (F j).1.1) (R v).wt H
  unfold bill
  dsimp only
  split
  next he =>
    change (run I f p.ops).coords = _ at he
    rw [he] at A
    have pos : 0 < ∏ j ∈ Finset.range p.ids.size, Binary.s V (v j) :=
      Finset.prod_pos fun j _ => (Binary.bounds V).pos (F j).1.1.le
    have hy := ((R v).wt i).trans_le ((B.M.lower V B.w i).trans price)
    have le := E.2.trans (div_le_div_of_nonneg_right
      (Real.log_le_log E.1 (A.trans (mul_le_mul_of_nonneg_left price pos.le)))
      (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)
    rw [Real.log_mul pos.ne' hy.ne',add_div] at le
    rw [value_add,value_scale,value_add,Rat.cast_neg,Rat.cast_one,neg_one_mul,← sub_eq_add_neg]
    exact sub_nonpos.mpr (le.trans (add_le_add (cost_le F _) pay))
  simp [value]

end Shannon.Weave

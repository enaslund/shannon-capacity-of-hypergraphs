module

public import Shannon.AdmTrees

@[expose] public section

/-!
# Products with a unit auxiliary

The two signed auxiliaries have value one.
Labels may represent entire fibers at their full unit value. Leaf 256
and above stand for empty branches.
-/
namespace Shannon.Adm.Partition
open Tensor AdmCircuit Linear Region

variable {V : Global adm} {y : ℕ → ℝ} {B : Bank Term} {ι : Type} {H : Weak ι}

def Fiber (V : Global adm) (y : ℕ → ℝ) (H : Weak ι) (L : ℕ → List ι) (v : ℕ → Linear) :=
  ∃ D : Host ι, ∃ w : ℕ → ℝ, Costs V D 1 ∧ Projects D H id ∧
    ∀ i, Covers V D id (L i) (w i) ∧ Represents y (v i) (fun _ => w i)

def Duo (V : Global adm) (y : ℕ → ℝ) (p : Tr Term) :=
  ∃ a, Tracks y p a ∧ unit V (vec a)

def signedLabels (i : ℕ) : List (Sign × Sign) :=
  (choices (letter (i/4))).flatMap fun j => (choices (letter i)).map fun k => (j,k)

def signedSide (p q : Tr Term) (i : ℕ) : Linear :=
  scalar (mul (incl one (vec p) (letter (i/4))) (incl one (vec q) (letter i)))

lemma incl_ok {p : Tr Term} {a : Tr ℝ} (h : Tracks y p a) (j : Option Sign) :
    OK y (incl one (vec p) j) (incl 1 (vec a) j) := by
  cases j with
  | none => exact one_ok
  | some j =>
    obtain ⟨r,s,t⟩ := h
    fin_cases j <;> assumption

lemma signedFiber {p q : Tr Term} (hp : Duo V y p) (hq : Duo V y q) :
    Fiber V y (together (Ak 2) (Ak 2)) signedLabels (signedSide p q) := by
  obtain ⟨a,ha,e⟩ := hp
  obtain ⟨b,hb,f⟩ := hq
  have h := (whole _ _ e.1 e.2).1.cross (whole _ _ f.1 f.2).1
  rw [one_mul] at h
  refine ⟨_,fun i => incl 1 (vec a) (letter (i/4)) * incl 1 (vec b) (letter i),h,
    fun _ _ _ ht => ht,fun i => ⟨?_,Represents.scalar (mul_ok (incl_ok ha _) (incl_ok hb _))⟩⟩
  refine cross_can (choice_cover e _) (choice_cover f _) ?_
  exact fun j k hj hk => List.mem_flatMap.mpr ⟨_,hj,List.mem_map.mpr ⟨_,hk,rfl⟩⟩

def front (n : ℕ) [NeZero n] (i : ℕ) := Fin.ofNat n (i/64)

def rectangles (n : ℕ) [NeZero n] (L : ℕ → List ι) (i : ℕ) : List (Fin n × ι) :=
  if i < 256 then (L (i%64)).map fun j => (front n i,j) else []

def layers {n : ℕ} [NeZero n] {τ : Type} [Zero τ] [Mul τ]
    (w : Fin n → τ) (v : ℕ → τ) (i : ℕ) : τ :=
  if i < 256 then w (front n i) * v (i%64) else 0

variable {L : ℕ → List ι} {v : ℕ → Linear} {n : ℕ} [NeZero n] {R : Weak (Fin n)}
    [∀ a b c, Decidable (R a b c)] [∀ a b c, Decidable (H a b c)]

lemma Fiber.bound (hy : Box y) (G : Good V y B) (h : Fiber V y H L v)
    (M : Model (Fin n)) (e : M.H = R) {t : Tree}
    (hc : t.check (rectangles n L) (together R H) = true)
    {q : Fin n → Linear} {w : Four ℝ → Fin n → ℝ}
    (hw : ∀ x, N4 x → Nonneg (w x)) (k : ∀ i, Represents y (q i) (fun x => w x i)) :
    Represents y (t.run B.prices (layers q v)) (fun x => M.price V (w x)) := by
  obtain ⟨P,hp⟩ := G.choose
  obtain ⟨D,u,hD,hπ,hu⟩ := h
  have hl : ∀ i, Represents y (layers q v i) (fun x => layers (w x) u i) := by
    intro i
    unfold layers
    by_cases hi : i < 256
    · simp only [ite_eq_left hi]
      exact (k _).times hy (hu _).2
    · simp only [ite_eq_right hi]
      exact Represents.zero
  obtain ⟨a,b,f,g,d⟩ := hp.run hy hl t
  refine ⟨a,b,f,g,fun x hx => (d x hx).trans ?_⟩
  by_cases hh : ∃ i, 0 < w x i
  · have c := (ground_cost V M (hw x hx) hh).cross hD
    rw [mul_one] at c
    apply c.bound
    refine Tree.sound _ _ hp.honest (π := id) ?_ ?_ t hc
    · intro i j k h
      exact ⟨e ▸ h.1,hπ _ _ _ h.2⟩
    intro i
    unfold layers rectangles
    split
    · refine cross_can (singleton V M (hw x hx) _) (hu _).1 ?_
      intro j k hj hk
      exact List.mem_map.mpr ⟨_,hk,Prod.ext (List.mem_singleton.mp hj).symm rfl⟩
    · exact Or.inl rfl
  · push Not at hh
    change t.run P.real (layers (w x) u) ≤ M.price V (w x)
    rw [Tree.zero hp.honest ?_]
    · exact M.nonneg V _
    · intro i
      unfold layers
      split
      · rw [(hh _).antisymm (hw x hx _),zero_mul]
      · rfl

def signedGate (B : Bank Term) (v : ℕ → Linear) (t : Tree) : Tr Term :=
  head (t.run B.prices (layers (vec (head basic)) v)).l

def evenGate (B : Bank Term) (v : ℕ → Linear) (t : Tree) : Four Term :=
  (t.run B.prices (layers basic.vec v)).l

lemma Fiber.signed (hy : Box y) (G : Good V y B) (h : Fiber V y H L v)
    {t : Tree} (hc : t.check (rectangles 3 L) (together (Ak 2) H) = true) :
    Supports V y (signedGate B v t) :=
  (h.bound (R := Ak 2) hy G Target.signed rfl hc (w := fun x => vec (head x))
    (q := vec (head basic))
    (fun _ hx => hx.head.vec) (basis_ok.head.vec)).supports (fun _ _ _ _ _ _ => le_rfl)

lemma N4.vec {x : Four ℝ} (h : N4 x) : Nonneg x.vec := by
  obtain ⟨a,b,c,d⟩ := h
  intro i
  fin_cases i <;> assumption

lemma Fiber.major (hy : Box y) (G : Good V y B) (h : Fiber V y H L v)
    {t : Tree} (hc : t.check (rectangles 4 L) (together evenRel H) = true) :
    Major V y (evenGate B v t) :=
  (h.bound (R := evenRel) hy G evenModel rfl hc (w := Four.vec) (q := basic.vec)
    (fun _ hx => hx.vec) basis_ok.vec).major (fun _ _ => le_rfl)

end Shannon.Adm.Partition

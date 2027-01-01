module

public import Shannon.BasisHost
public import Shannon.ActiveLayer

@[expose] public section

/-!
# Weighted prices of the seven initial supports

On each independent set, count according to how many of the two
distinguished forms vanish. These counts give quadratic polynomials
in the common exceptional weight. The colors of a bipartite terminal
need not have equal mass. Symmetry allows averaging their prices.
-/

noncomputable section
namespace Shannon.Axial.Basis
open Tensor Target Region
open Words (crossing)
open FiniteTree (Fits)

variable {t : ℝ} {V : Global cap}

abbrev On (V : Global cap) (t : ℝ) (l : List ℕ) (a : ℝ) :=
  Has V (host (grid t)) (slice l) a

private def counts : List Site → ℕ × ℕ × ℕ
  | [] => (0, 0, 0)
  | s :: l =>
    let r := counts l
    if first (letter s) = 0 ∧ second (letter s) = 0 then (r.1, r.2.1, r.2.2 + 1)
    else if first (letter s) = 0 ∨ second (letter s) = 0 then (r.1, r.2.1 + 1, r.2.2)
    else (r.1 + 1, r.2)

private lemma tally (ht : 0 < t) (l : List Site) :
    (l.map fun s => ((grid t).val.mass (letter s) : ℝ)).sum =
      (counts l).1 + (counts l).2.1 * t + (counts l).2.2 * t ^ 2 := by
  induction l with
  | nil => simp [counts]
  | cons s l ih =>
    rw [List.map_cons, List.sum_cons, ih, counts]
    change (mass t (letter s) : ℝ) + _ = _
    by_cases u : first (letter s) = 0 <;> by_cases v : second (letter s) = 0 <;>
      simp [mass, u, v, Real.coe_toNNReal _ ht.le] <;> ring

private def Count (l : List ℕ) (a b c : ℕ) :=
  (sites l).Nodup ∧ counts (sites l) = (a, b, c) ∧
    ∀ i ∈ l, ∀ j ∈ l, ∀ k ∈ l, crossing i j k = false

private theorem value (V : Global cap) (ht : 0 < t) {l : List ℕ} {a b c : ℕ}
    (h : Count l a b c) (ha : 0 < a) :
    On V t l (a + b * t + c * t ^ 2) := by
  obtain ⟨hn, hc, hf⟩ := h
  have e := tally ht (sites l)
  rw [hc] at e
  have hp : 0 < (a : ℝ) + b * t + c * t ^ 2 := by positivity
  rw [← e] at hp ⊢
  refine Region.independent V hn (fun s hs => ⟨s, hs, rfl⟩) ?_ hp
  intro r hr s hs u hu h
  exact (read hr hs hu h).resolve_left (by
    rw [hf _ (listed hr).1 _ (listed hs).1 _ (listed hu).1]; decide)

private lemma merge {ι : Type} [Fintype ι] [Nonempty ι] {l : List ℕ}
    {w : ι → ℝ} {L : ι → List ℕ} {M : Model ι}
    (hf : Fits crossing M L) (sub : ∀ i, ∀ j ∈ L i, j ∈ l)
    (A : ∀ i, On V t (L i) (w i)) : On V t l (M.price V w) := by
  refine Region.node (G := grid t) (P := fun i => slice (L i)) M A
    (fun i _ h => widen h (sub i)) ?_
  rintro i j k _ _ _ ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩ ⟨u, hu, rfl⟩ h
  apply hf i j k _ (listed hr).1 _ (listed hs).1 _ (listed hu).1
  exact (read hr hs hu h).imp_right (fun ⟨e, f⟩ => ⟨congrArg Prod.fst e, congrArg Prod.fst f⟩)

variable {a b c : ℝ} {l m n : List ℕ}

private lemma pair {M : Model (Fin 2)} (A : On V t l a) (B : On V t m b)
    (f : Fits crossing M ![l, m]) : On V t (l++m) (M.price V ![a, b]) := by
  apply merge f
  · intro i
    fin_cases i <;> simp <;> grind
  · intro i
    fin_cases i
    · exact A
    · exact B

private lemma add (A : On V t l a) (B : On V t m b)
    (f : Fits crossing Seven.sumModel ![l, m]) : On V t (l++m) (a + b) := by
  obtain ⟨_, X, hX, g⟩ := pair A B f
  exact ⟨add_pos A.pos B.pos, X, (Seven.sum_lower V a b A.pos B.pos.le).trans hX, g⟩

def term (V : Global cap) (h u : ℝ) := K V (h / 2) (h / 2) u

private lemma tri (A : On V t l a) (B : On V t m b) (C : On V t n c)
    (f : Fits crossing ternary ![l, m, n]) :
    On V t (l++m++n) (term V (a + b) c) := by
  have h : On V t (l++m++n) (K V a b c) := by
    apply merge f
    · intro i
      fin_cases i <;> simp <;> grind
    · intro i
      fin_cases i
      · exact A
      · exact B
      · exact C
  obtain ⟨_, X, hX, g⟩ := h
  exact ⟨Base.terminal_pos V (half_pos (add_pos A.pos B.pos)), X,
    (K_balance V A.pos.le B.pos.le C.pos.le).trans hX, g⟩

private lemma colored (V : Global cap) (ht : 0 < t) (j a b c d e f g : ℕ)
    (hp : 0 < a ∧ 0 < d ∧ 0 < g)
    (h : Count [j, j + 1] a b c ∧ Count [j + 2, j + 3] d e f ∧ Count [j + 4] g 0 0 ∧
      Fits crossing ternary ![[j, j + 1], [j + 2, j + 3], [j + 4]]) :
    On V t [j, j + 1, j + 2, j + 3, j + 4]
      (term V ((a + d : ℕ) + (b + e : ℕ) * t + (c + f : ℕ) * t ^ 2) g) := by
  obtain ⟨p, q, r, hf⟩ := h
  have u := tri (value V ht p hp.1) (value V ht q hp.2.1) (value V ht r hp.2.2) hf
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add]
  rw [show (a : ℝ) + d + (b + e) * t + (c + f) * t ^ 2 = (a + b * t + c * t ^ 2) +
    (d + e * t + f * t ^ 2) by ring]
  simp only [Nat.cast_zero, zero_mul, add_zero] at u
  exact u

def base (t : ℝ) := 32 + 24 * t + 8 * t ^ 2
def active (t : ℝ) := 36 + 24 * t + 4 * t ^ 2
def edge (V : Global cap) (t : ℝ) := term V (active t) 4

private lemma ordinary (V : Global cap) (ht : 0 < t) (j : ℕ) (hj : j = 1000 ∨ j = 2000) :
    On V t (Base.ordinary j false) (base t + active t + edge V t) ∧
    On V t (Base.ordinary j true) (base t + 2 * edge V t) := by
  have s := value (l := [j, j + 1]) V ht (a := 32) (b := 24) (c := 8)
    (by rcases hj with rfl|rfl <;> unfold Count <;> decide +kernel) (by decide)
  have r := value (l := [j + 20, j + 21, j + 22, j + 23]) V ht (a := 36) (b := 24) (c := 4)
    (by rcases hj with rfl|rfl <;> unfold Count <;> decide +kernel) (by decide)
  have z := colored V ht (j + 10) 22 8 2 14 16 2 4 (by decide)
    (by rcases hj with rfl|rfl <;> unfold Count Fits ternary C3 <;> decide +kernel)
  have w := colored V ht (j + 20) 22 8 2 14 16 2 4 (by decide)
    (by rcases hj with rfl|rfl <;> unfold Count Fits ternary C3 <;> decide +kernel)
  norm_num at s r z w
  have p := add s r (by rcases hj with rfl|rfl <;> unfold Fits Seven.sumModel <;> decide +kernel)
  have q := add s w (by rcases hj with rfl|rfl <;> unfold Fits Seven.sumModel <;> decide +kernel)
  rw [two_mul, ← add_assoc]
  exact ⟨add p z (by rcases hj with rfl|rfl <;> unfold Fits Seven.sumModel <;> decide +kernel),
    add q z (by rcases hj with rfl|rfl <;> unfold Fits Seven.sumModel <;> decide +kernel)⟩

def markP (V : Global cap) (t : ℝ) := 64 + 16 * t + term V (44 + 32 * t + 4 * t ^ 2) 6
def markQ (V : Global cap) (t : ℝ) := 86 + 32 * t + 2 * t ^ 2 + term V (22 + 16 * t + 2 * t ^ 2) 2

private lemma marks (V : Global cap) (ht : 0 < t) :
    On V t (Base.marked 1100) (markP V t) ∧ On V t (Base.marked 2100) (markQ V t) := by
  have p := value (l := [1100, 1101]) V ht (a := 64) (b := 16) (c := 0)
    (by unfold Count; decide +kernel) (by decide)
  have q := value (l := [2100, 2101]) V ht (a := 86) (b := 32) (c := 2)
    (by unfold Count; decide +kernel) (by decide)
  have x := colored V ht 1110 22 16 2 22 16 2 6 (by decide)
    (by unfold Count Fits ternary C3; decide +kernel)
  have y := colored V ht 2110 11 8 1 11 8 1 2 (by decide)
    (by unfold Count Fits ternary C3; decide +kernel)
  norm_num at p q x y
  exact ⟨add p x (by unfold Fits Seven.sumModel; decide +kernel),
    add q y (by unfold Fits Seven.sumModel; decide +kernel)⟩

def inner (V : Global cap) (t : ℝ) := 15 + 12 * t + t ^ 2 + term V (11 + 8 * t + t ^ 2) 1
def outer (V : Global cap) (t : ℝ) := 56 + 8 * t + term V (2 * inner V t) 8

private lemma nested (V : Global cap) (ht : 0 < t) : On V t Base.nested (outer V t) := by
  have u := value (l := [1200, 1201]) V ht (a := 56) (b := 8) (c := 0)
    (by unfold Count; decide +kernel) (by decide)
  have p := value (l := [1210, 1211]) V ht (a := 15) (b := 12) (c := 1)
    (by unfold Count; decide +kernel) (by decide)
  have q := value (l := [1212, 1213]) V ht (a := 15) (b := 12) (c := 1)
    (by unfold Count; decide +kernel) (by decide)
  have r := value (l := [1214, 1215]) V ht (a := 8) (b := 0) (c := 0)
    (by unfold Count; decide +kernel) (by decide)
  have x := colored V ht 1220 6 4 0 5 4 1 1 (by decide)
    (by unfold Count Fits ternary C3; decide +kernel)
  have y := colored V ht 1230 5 4 1 6 4 0 1 (by decide)
    (by unfold Count Fits ternary C3; decide +kernel)
  norm_num at u p q r x y
  have a := add p x (by unfold Fits Seven.sumModel; decide +kernel)
  have b := add q y (by unfold Fits Seven.sumModel; decide +kernel)
  have h := tri a b r (by unfold Fits ternary C3; decide +kernel)
  rw [outer, two_mul]
  exact add u h (by unfold Fits Seven.sumModel; decide +kernel)

def prices (V : Global cap) (t : ℝ) : Role → ℝ :=
  let u := base t + active t + edge V t
  let w := base t + 2 * edge V t
  ![12, S V u (markP V t), S V u (outer V t), S V w (markP V t),
    S V u (markQ V t), S V w (markQ V t), S V u (markQ V t)]

theorem portions (V : Global cap) (ht : 0 < t) (i : Fin 7) :
    Has V (host (grid t)) (fun x => Base.slice (Base.pieces i) (project x))
      (![base t + edge V t, 22 + 8 * t + 2 * t ^ 2, 14 + 16 * t + 2 *
        t ^ 2, 4, markP V t, 4, 8] i) := by
  have p : On V t (Base.pieces i)
      (![base t + edge V t, 22 + 8 * t + 2 * t ^ 2, 14 + 16 * t + 2 *
        t ^ 2, 4, markP V t, 4, 8] i) := by
    have s := value (l := [1000, 1001]) V ht (a := 32) (b := 24) (c := 8)
      (by unfold Count; decide +kernel) (by decide)
    have z := colored V ht 1010 22 8 2 14 16 2 4 (by decide)
      (by unfold Count Fits ternary C3; decide +kernel)
    have a := value (l := [1020, 1021]) V ht (a := 22) (b := 8) (c := 2)
      (by unfold Count; decide +kernel) (by decide)
    have b := value (l := [1022, 1023]) V ht (a := 14) (b := 16) (c := 2)
      (by unfold Count; decide +kernel) (by decide)
    have c := value (l := [1024]) V ht (a := 4) (b := 0) (c := 0)
      (by unfold Count; decide +kernel) (by decide)
    have w := value (l := [2014, 5]) V ht (a := 8) (b := 0) (c := 0)
      (by unfold Count; decide +kernel) (by decide)
    norm_num at s z a b c w
    fin_cases i
    · exact add s z (by unfold Fits Seven.sumModel; decide +kernel)
    · exact a
    · exact b
    · exact c
    · exact (marks V ht).1
    · exact c
    · exact w
  refine Has.weaken p ?_
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨hi, hw, he⟩ := listed hs
  exact ⟨_, hi, _, hw, he⟩

theorem initial_priced (V : Global cap) (ht : 0 < t) :
    Priced (supports t) V (prices V t) := by
  intro i d
  apply move d
  obtain ⟨p, a⟩ := ordinary V ht 1000 (Or.inl rfl)
  obtain ⟨q, b⟩ := ordinary V ht 2000 (Or.inr rfl)
  obtain ⟨m, n⟩ := marks V ht
  have u := nested V ht
  have v := value (l := [0, 1]) V ht (a := 12) (b := 0) (c := 0)
    (by unfold Count; decide +kernel) (by decide)
  norm_num at v
  have s := pair (M := ordered) q n (by unfold Fits ordered S2; decide +kernel)
  fin_cases i
  · exact v
  · exact pair (M := ordered) p m (by unfold Fits ordered S2; decide +kernel)
  · exact pair (M := ordered) p u (by unfold Fits ordered S2; decide +kernel)
  · exact pair (M := ordered) a m (by unfold Fits ordered S2; decide +kernel)
  · exact s
  · exact pair (M := ordered) b n (by unfold Fits ordered S2; decide +kernel)
  · exact s

theorem start (V : Global cap) (ht : 0 < t) :
    Fit V (K V 1 1 t ^ 2 * capacity C3 ^ 5) (prices V t) :=
  ⟨_, _, initial_priced V ht, cost V t⟩

end Shannon.Axial.Basis

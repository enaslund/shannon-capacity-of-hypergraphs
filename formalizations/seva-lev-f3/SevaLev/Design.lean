module

public import SevaLev.Masks

/-!
# Binary designs

The ten masks are specified on singleton positions, so we complement
them when working with doubled masks. The twelve-point construction
uses doubled masks from the start. Six positions are expanded by
replacing the doubled letter by 01 or 10 and the singleton by 11.
-/

@[expose] public section
namespace Shannon.Lev.Design

def pop (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pop x n + if x.testBit n then 1 else 0

/-- The order on bits begins with the least significant bit. -/
def ten := [11,13,21,22,26,35,38,44,49,56].map (63 ^^^ ·)

/-- The eleven translates of {∞,0,1,2,4,7} modulo 11 and their complements.
Positions 5 and 6 are exchanged throughout so the six split positions
are consecutive. Explicit masks keep kernel reduction short. -/
def blocks : List ℕ :=
  [ 237, 442, 603, 807, 980, 1142, 1309, 1475, 1678, 1713, 1896,
    2199, 2382, 2417, 2620, 2786, 2953, 3115, 3288, 3492, 3653, 3858]

/-- Add the 165 four-subsets contained in none of those blocks. -/
def design := blocks ++
  [ 15, 30, 46, 51, 53, 57, 71, 85, 92, 99, 106, 120, 139,
    153, 156, 163, 166, 180, 198, 202, 209, 210, 240, 267, 275, 278,
    297, 300, 308, 325, 329, 338, 344, 354, 356, 389, 390, 396, 401,
    417, 456, 480, 525, 533, 534, 553, 554, 562, 582, 588, 609, 612,
    624, 643, 645, 658, 664, 676, 680, 705, 712, 778, 780, 785, 792,
    816, 833, 834, 898, 928, 1031, 1043, 1050, 1061, 1068, 1080, 1097, 1098,
    1100, 1105, 1121, 1157, 1161, 1170, 1172, 1186, 1192, 1220, 1248, 1286, 1290,
    1313, 1314, 1328, 1348, 1360, 1416, 1424, 1539, 1545, 1556, 1560, 1570, 1572,
    1602, 1616, 1728, 1793, 1796, 1920, 2061, 2073, 2074, 2085, 2086, 2098, 2115,
    2121, 2130, 2132, 2148, 2152, 2186, 2188, 2209, 2216, 2224, 2241, 2244, 2307,
    2309, 2324, 2328, 2338, 2344, 2434, 2448, 2496, 2563, 2566, 2570, 2577, 2593,
    2632, 2640, 2692, 2704, 2820, 2848, 2880, 3078, 3084, 3089, 3092, 3120, 3138,
    3168, 3201, 3202, 3329, 3336, 3392, 3592, 3616, 3712]

/-- Strictly increasing adjacent keys certify distinctness in linear time. -/
private def key (x : ℕ) := (6 - pop x 12) * 4096 + x

private lemma unique : design.Nodup := by
  have sorted : (design.map key).IsChain (· < ·) := by decide +kernel
  exact List.Nodup.of_map key ((List.isChain_iff_pairwise.mp sorted).imp fun e => e.ne)

theorem design_independent : Independent design :=
  Masks.independent_ok (by decide +kernel) unique (by decide +kernel)

/-!
## Codes for the two mask families

The masks use a set bit for a doubled letter. Thus zero bits contribute
a factor of z when computing the generating polynomial of a code.
-/

/-- The positions of a mask carry zeros. -/
def bit (x i : ℕ) : Fin 2 := if x.testBit i then 0 else 1

variable {n : ℕ} {l : List ℕ}

theorem code (hl : Independent l) (hn : ∀ x ∈ l, x < 2^n) :
    IsCode S2 (fun i : Fin l.length => fun j : Fin n => bit (l.get i) j) := by
  intro i j k h
  have atBit (a) : S2 (bit (l.get i) a) (bit (l.get j) a) (bit (l.get k) a) := by
    by_cases b : a < n
    · exact h ⟨a,b⟩
    have e (u : Fin l.length) : bit (l.get u) a = 1 := by
      rw [bit, Nat.testBit_lt_two_pow ((hn _ (l.get_mem u)).trans_le
        (Nat.pow_le_pow_right (by decide) (le_of_not_gt b)))]
      rfl
    rw [e, e, e]
    unfold S2; decide
  have r : Reads (l.get i) (l.get j) (l.get k) := by
    have t (a : ℕ) :
        ((l.get i ||| l.get j).testBit a = (l.get j ||| l.get k).testBit a) ∧
        ((l.get j ||| l.get k).testBit a = (l.get k ||| l.get i).testBit a) := by
      have u := atBit a
      simp only [Nat.testBit_or]
      unfold bit at u
      generalize (l.get i).testBit a = x, (l.get j).testBit a = y,
        (l.get k).testBit a = z at u ⊢
      revert x y z
      unfold S2; decide
    exact ⟨Nat.eq_of_testBit_eq (fun a => (t a).1), Nat.eq_of_testBit_eq (fun a => (t a).2)⟩
  obtain ⟨p,q⟩ := hl.2 _ (l.get_mem i) _ (l.get_mem j) _ (l.get_mem k) r
  exact ⟨hl.1.get_inj_iff.mp p, hl.1.get_inj_iff.mp q⟩

lemma digit_product (z : ℝ) (x n : ℕ) :
    (∏ j : Fin n, ![(1:ℝ),z] (bit x j)) = z^(n - pop x n) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => ![(1:ℝ),z] (bit x i))]
  suffices ∀ m : ℕ, (∏ j ∈ Finset.range m, ![(1:ℝ),z] (bit x j)) =
      z^(m - pop x m) ∧ pop x m ≤ m from (this n).1
  intro m
  induction m with
  | zero => simp [pop]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih.1, pop, bit]
    split
    · simpa using ih.2
    · rw [show m+1-(pop x m + 0) = m-pop x m+1 by omega, pow_succ]
      simp; omega

/-- A ten-word code with pairwise intersecting singleton supports. -/
theorem ten_words : ∃ w : Fin 10 → Fin 6 → Fin 2, IsCode S2 w ∧
    (∀ i, (∑ j, (w i j).val) = 3) ∧ ∀ i j, ∃ a, w i a = 1 ∧ w j a = 1 := by
  refine ⟨fun i j => bit (ten.get i) j, code (l := ten) (by decide +kernel) (by decide), ?_⟩
  decide +kernel

/-!
## Splitting six of the twelve positions

A singleton becomes 11. A doubled letter gives a free choice of
01 or 10. Projection preserves weak triples and, for each doubled
letter, a weak triple of choices must be constant.
-/

private abbrev B := Fin 2
private abbrev J := Fin 6
private abbrev Choice (x : ℕ) := {j : J // bit x (6 + j.val) = 0} → B

private def chooseBit {x : ℕ} (a : Choice x) (j : J) :=
  if h : bit x (6+j.val) = 0 then a ⟨j,h⟩ else 0

private def pair (b t : B) : B × B := if b = 0 then (t, t+1) else (1,1)
private def splitPair (x : ℕ) (a : Choice x) (j : J) :=
  pair (bit x (6+j.val)) (chooseBit a j)

private def expand (x : ℕ) (a : Choice x) : Fin 18 → B :=
  Fin.append (fun j : J => bit x j) <|
    Fin.append (fun j => (splitPair x a j).1) (fun j => (splitPair x a j).2)

private def rel (x y z : B × B) := S2 x.1 y.1 z.1 ∧ S2 x.2 y.2 z.2

private lemma split_read : ∀ b c d x y z, rel (pair b x) (pair c y) (pair d z) →
    S2 b c d ∧ (b = 0 → c = 0 → d = 0 → x = y ∧ y = z) := by
  unfold rel S2; decide

private abbrev Index (l : List ℕ) := Σ i, Choice (l.get i)

private lemma expand_code {l : List ℕ} (hl : Independent l) (hn : ∀ x ∈ l, x < 2^12) :
    IsCode S2 (fun a : Index l => expand (l.get a.1) a.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ ⟨k,c⟩ h
  have read (t : J) := split_read (bit (l.get i) (6+t.val)) (bit (l.get j) (6+t.val))
    (bit (l.get k) (6+t.val)) (chooseBit a t) (chooseBit b t) (chooseBit c t) (by
      constructor
      · simpa only [expand, Fin.append_right, Fin.append_left, splitPair] using h ((t.castAdd 6).natAdd 6)
      · simpa only [expand, Fin.append_right, splitPair] using h ((t.natAdd 6).natAdd 6))
  obtain ⟨rfl,rfl⟩ := code hl hn i j k (by
    refine Fin.addCases (m := 6) (n := 6) ?_ ?_
    · intro t
      simpa only [expand, Fin.append_left, Fin.val_castAdd] using h (t.castAdd 12)
    · exact fun t => (read t).1)
  have eq (t : {j : J // bit (l.get i) (6+j.val) = 0}) : a t = b t ∧ b t = c t := by
    simpa only [chooseBit, dite_eq_left t.property] using
      (read t).2 t.property t.property t.property
  have e := funext fun t => (eq t).1
  have f := funext fun t => (eq t).2
  rw [e,f]
  exact ⟨rfl,rfl⟩

private lemma expand_weight (x : ℕ) (a : Choice x) (z : ℝ) :
    ∏ j, ![(1 : ℝ), z] (expand x a j) = z ^ (12 - pop x 12) * z^6 := by
  have eq (b t) : ![1,z] (pair b t).1 * ![1,z] (pair b t).2 = ![1,z] b * z := by
    fin_cases b <;> fin_cases t <;> simp [pair]
  rw [← digit_product, Fin.prod_univ_add (a := 6) (b := 12),
    Fin.prod_univ_add (a := 6) (b := 6), Fin.prod_univ_add (a := 6) (b := 6)]
  simp only [expand, Fin.append_left, Fin.append_right, splitPair, ← Finset.prod_mul_distrib,
    eq, Fin.val_natAdd, Fin.val_castAdd]
  simp [Finset.prod_mul_distrib, mul_assoc]

private lemma choices (x : ℕ) : Fintype.card (Choice x) = 2 ^ pop (x >>> 6) 6 := by
  have count (m) : ∑ j ∈ Finset.range m, (if bit x (6+j) = 0 then 1 else 0) =
      pop (x >>> 6) m := by
    induction m with
    | zero => simp [pop]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pop, Nat.testBit_shiftRight, bit]
      split <;> simp
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype, Finset.card_filter]
  rw [← count, ← Fin.sum_univ_eq_sum_range (fun j => if bit x (6+j) = 0 then 1 else 0)]

/-- List the original mask size once for each choice of split bits. -/
private def counts (l : List ℕ) :=
  l.flatMap (fun x => List.replicate (2 ^ pop (x >>> 6) 6) (pop x 12))

private lemma enumerate {l : List ℕ} (hl : Independent l) (hn : ∀ x ∈ l, x < 2^12)
    (p : counts l = List.replicate 212 6 ++ List.replicate 786 4) :
    ∃ w : Fin 998 → Fin 18 → Fin 2, IsCode S2 w ∧ ∀ z : ℝ,
      (∑ i, ∏ j, ![1,z] (w i j)) = 786*z^14 + 212*z^12 := by
  let v (a : Index l) := expand (l.get a.1) a.2
  have mass (z : ℝ) : (∑ i, ∏ j, ![1,z] (v i j)) = 786*z^14 + 212*z^12 := by
    let f (a : ℕ) := z ^ (12 - a) * z^6
    have e := congrArg (fun r : List ℕ => (r.map f).sum) p
    simp only [counts, List.map_flatten, List.flatMap_def, List.sum_flatten, List.map_map,
      List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
      nsmul_eq_mul, Function.comp_def] at e
    rw [Fintype.sum_sigma]
    simp only [v, expand_weight, Finset.sum_const, Finset.card_univ, choices, nsmul_eq_mul]
    rw [← List.sum_ofFn]
    have u := List.map_ofFn (f := l.get)
      (g := fun x => ((2 ^ pop (x >>> 6) 6 : ℕ) : ℝ) * f (pop x 12))
    rw [List.ofFn_get] at u
    refine Eq.trans (congrArg List.sum u.symm) ?_
    convert! e using 1
    norm_num [f]
    ring
  have len : Fintype.card (Index l) = 998 := by
    have h := mass 1
    norm_num [show ∀ b, ![(1 : ℝ),1] b = 1 by intro b; fin_cases b <;> rfl] at h
    simp only [Index, Choice, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast h
  rw [← len]
  let e := (Fintype.equivFin (Index l)).symm
  refine ⟨fun i => v (e i), ?_, fun z => (e.sum_comp _).trans (mass z)⟩
  intro i j k h
  obtain ⟨a,b⟩ := expand_code hl hn (e i) (e j) (e k) h
  exact ⟨e.injective a, e.injective b⟩

/-- The full expansion, including its word weight enumerator. -/
theorem design_words : ∃ w : Fin 998 → Fin 18 → Fin 2, IsCode S2 w ∧ ∀ z : ℝ,
    (∑ i, ∏ j, ![1,z] (w i j)) = 786*z^14 + 212*z^12 :=
  enumerate design_independent (by decide +kernel) (by decide +kernel)

end Shannon.Lev.Design

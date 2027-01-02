module

public import F5Four.Basic
public import Mathlib.Data.Fintype.Sigma

/-!
# The cost of a temporary label

A labeled code only has to recover the objects when labels agree in
each opposite pair. The supremum of the normalized gains defines a
single exponent p in [0, 1]. A block that recovers two successive
inputs can be fed by two independent copies of any labeled code.
-/

@[expose] public section
noncomputable section
namespace Shannon.Four
open Fintype Real

abbrev size (I : Type) [Fintype I] : ℝ := card I

variable {I J U L K : Type} {n m : ℕ}

def Pack (w : I → Word n) (f : I → K) : Prop :=
  ∀ a b c d, Line (w a) (w b) (w c) (w d) → f a = f c → f b = f d →
    a = b ∧ a = c ∧ a = d

/-- Read the inputs in order. Once the first is common we can read the
second, and once both are common we recover all four objects. -/
def Recovers (u v : J → U) (a b c d : J) : Prop :=
  u a = u c ∧ u b = u d ∧ (u a = u b →
    v a = v c ∧ v b = v d ∧ (v a = v b → a = b ∧ a = c ∧ a = d))

def Carrier (w : J → Word n) (u v : J → U) (f : J → L) : Prop :=
  ∀ a b c d, Line (w a) (w b) (w c) (w d) → f a = f c → f b = f d →
    Recovers u v a b c d

def concat (w : I → Word n) (a : Fin m → I) : Word (m*n) :=
  fun i => w (a (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

lemma Line.read {w : I → Word n} {a b c d : Fin m → I}
    (h : Line (concat w a) (concat w b) (concat w c) (concat w d)) (i : Fin m) :
    Line (w (a i)) (w (b i)) (w (c i)) (w (d i)) :=
  .of_apply fun t => by
    simpa only [concat, Equiv.symm_apply_apply] using h.apply (finProdFinEquiv (i, t))

lemma Pack.pow {w : I → Word n} {f : I → K} (h : Pack w f) (m : ℕ) :
    Pack (concat (m := m) w) (fun a => f ∘ a) := by
  intro a b c d l e g
  have t i := h _ _ _ _ (l.read i) (congrFun e i) (congrFun g i)
  exact ⟨funext fun i => (t i).1, funext fun i => (t i).2.1, funext fun i => (t i).2.2⟩

lemma Carrier.pow {w : J → Word n} {u v : J → U} {f : J → L} (h : Carrier w u v f)
    (m : ℕ) : Carrier (concat (m := m) w) (fun a => u ∘ a) (fun a => v ∘ a) (fun a => f ∘ a) := by
  intro a b c d l e g
  have t i := h _ _ _ _ (l.read i) (congrFun e i) (congrFun g i)
  refine ⟨funext fun i => (t i).1, funext fun i => (t i).2.1, fun hu => ?_⟩
  have s i := (t i).2.2 (congrFun hu i)
  refine ⟨funext fun i => (s i).1, funext fun i => (s i).2.1, fun hv => ?_⟩
  have z i := (s i).2.2 (congrFun hv i)
  exact ⟨funext fun i => (z i).1, funext fun i => (z i).2.1, funext fun i => (z i).2.2⟩

variable [Fintype I] [Fintype K] [Fintype J] [Fintype U] [Fintype L]

lemma size_pos (I : Type) [Fintype I] [Nonempty I] : 0 < size I :=
  Nat.cast_pos.mpr card_pos

lemma size_fun (m : ℕ) (I : Type) [Fintype I] : size (Fin m → I) = size I ^ m := by
  simp [size]

lemma sum_fibers (g : I → K) [DecidableEq K] :
    ∑ k : K, size {i // g i = k} = size I := by
  unfold size
  rw [← Nat.cast_sum, ← card_sigma, card_congr (Equiv.sigmaFiberEquiv g)]

/-- A supremum over all dimensions and all finite label alphabets. -/
def gains : Set ℝ := {r | 0 ≤ r ∧ ∃ (n : ℕ) (I K : Type) (_ : Fintype I) (_ : Fintype K)
    (w : I → Word n) (f : I → K), Pack w f ∧ 1 < size K ∧ theta54 ^ n * size K ^ r ≤ size I}

def price : ℝ := sSup gains

private lemma zero_mem : 0 ∈ gains := by
  refine ⟨le_rfl, 0, Unit, Fin 2, inferInstance, inferInstance, fun _ => 0, fun _ => 0, ?_, ?_, ?_⟩
  · intro a b c d _ _ _
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · norm_num [size]
  · norm_num [size]

lemma Pack.coarse {w : I → Word n} {f : I → K} (h : Pack w f) :
    size I ≤ theta54 ^ n * size K := by
  classical
  have t (k : K) : Code (fun i : {i // f i = k} => w i.val) := by
    intro a b c d l
    have z := h _ _ _ _ l (a.property.trans c.property.symm) (b.property.trans d.property.symm)
    exact ⟨Subtype.ext z.1, Subtype.ext z.2.1, Subtype.ext z.2.2⟩
  calc
    _ = ∑ k : K, size {i // f i = k} := (sum_fibers f).symm
    _ ≤ ∑ _k : K, theta54 ^ n :=
      Finset.sum_le_sum fun k _ => (Nat.cast_le.mpr (t k).le).trans (card_le n)
    _ = _ := by simp [size, mul_comm]

private lemma gain_le : 1 ∈ upperBounds gains := by
  rintro r ⟨_, n, I, K, _, _, w, f, h, hk, t⟩
  have g := le_of_mul_le_mul_left (t.trans h.coarse) (pow_pos theta_pos n)
  exact (Real.rpow_le_rpow_left_iff hk).mp (g.trans_eq (Real.rpow_one _).symm)

lemma price_nn : 0 ≤ price := le_csSup ⟨_, gain_le⟩ zero_mem
lemma price_le : price ≤ 1 := csSup_le ⟨_, zero_mem⟩ gain_le

lemma Pack.le {w : I → Word n} {f : I → K} (h : Pack w f) :
    size I ≤ theta54 ^ n * size K ^ price := by
  have ht := theta_pos
  by_cases hI : Nonempty I
  swap
  · have := not_nonempty_iff.mp hI
    simp only [size, card_eq_zero, Nat.cast_zero]
    positivity
  have hi := size_pos I
  let : Nonempty K := hI.map f
  have hk := size_pos K
  rcases lt_or_eq_of_le (show 1 ≤ size K by exact_mod_cast (show 1 ≤ card K from card_pos)) with b|b
  swap
  · simpa [← b] using h.coarse
  apply (Real.log_le_log_iff hi (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hk, ← sub_le_iff_le_add',
    ← div_le_iff₀ (Real.log_pos b)]
  by_cases hn : 0 ≤ log (size I) - log (theta54 ^ n)
  swap
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) (Real.log_pos b).le) price_nn
  apply le_csSup ⟨1, gain_le⟩
  refine ⟨div_nonneg hn (Real.log_pos b).le, n, I, K, inferInstance, inferInstance, w, f, h, b, ?_⟩
  apply (Real.log_le_log_iff (by positivity) hi).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hk,
    div_mul_cancel₀ _ (Real.log_pos b).ne']
  exact le_of_eq (add_sub_cancel _ _)

/-- Two old objects and a new block. Partition all triples by the two
offsets between the block's inputs and the encoded old labels. Each
part is a labeled code in its own right. -/
lemma Carrier.feed {w : I → Word n} {f : I → K} {z : J → Word m} {u v : J → U} {g : J → L}
    (h : Carrier z u v g) (t : Pack w f) (hk : card K ≤ card U) [Nonempty U] :
    size I ^ 2 * size J ≤ size U ^ 2 * (theta54 ^ (n + n + m) * size L ^ price) := by
  classical
  let A := ZMod (card U)
  have : NeZero (card U) := ⟨card_pos.ne'⟩
  let e : U ≃ A := Fintype.equivOfCardEq (ZMod.card _).symm
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le hk
  let y := e ∘ s ∘ f
  let key (a : I × I × J) := (e (u a.2.2) - y a.1, e (v a.2.2) - y a.2.1)
  have pull {a b : I} {i j : U} (d : e i - y a = e j - y b) (r : i = j) : f a = f b :=
    s.injective (e.injective (sub_right_inj.mp (r ▸ d : e j - y a = e j - y b)))
  have part (k : A × A) :
      Pack (fun a : {a // key a = k} =>
        Fin.append (Fin.append (w a.val.1) (w a.val.2.1)) (z a.val.2.2))
        (fun a => g a.val.2.2) := by
    rintro ⟨⟨a, i, x⟩, ha⟩ ⟨⟨b, j, y'⟩, hb⟩ ⟨⟨c, o, z'⟩, hc⟩ ⟨⟨d, p, r⟩, hd⟩ l h₁ h₂
    have l₁ : Line (w a) (w b) (w c) (w d) := .of_apply fun q => by
      simpa only [Fin.append_left] using l.apply (Fin.castAdd m (Fin.castAdd n q))
    have l₂ : Line (w i) (w j) (w o) (w p) := .of_apply fun q => by
      simpa only [Fin.append_left, Fin.append_right] using l.apply (Fin.castAdd m (Fin.natAdd n q))
    have l₃ : Line (z x) (z y') (z z') (z r) := .of_apply fun q => by
      simpa only [Fin.append_right] using l.apply (Fin.natAdd (n+n) q)
    have h₃ := h _ _ _ _ l₃ h₁ h₂
    have ac := Prod.mk.inj (ha.trans hc.symm)
    have bd := Prod.mk.inj (hb.trans hd.symm)
    obtain ⟨rfl, rfl, rfl⟩ := t _ _ _ _ l₁ (pull ac.1 h₃.1) (pull bd.1 h₃.2.1)
    have h₄ := h₃.2.2 (e.injective (sub_left_inj.mp (Prod.mk.inj (ha.trans hb.symm)).1))
    obtain ⟨rfl, rfl, rfl⟩ := t _ _ _ _ l₂ (pull ac.2 h₄.1) (pull bd.2 h₄.2.1)
    obtain ⟨rfl, rfl, rfl⟩ :=
      h₄.2.2 (e.injective (sub_left_inj.mp (Prod.mk.inj (ha.trans hb.symm)).2))
    exact ⟨rfl, rfl, rfl⟩
  have b := Finset.sum_le_sum (s := Finset.univ) (fun k _ => (part k).le)
  rw [sum_fibers key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at b
  simpa only [size, card_prod, Nat.cast_mul, A, ZMod.card, sq, mul_assoc] using b

private lemma amplify {x y r b : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (h : ∀ i j : ℕ, i * x ≤ j * y → i * x * r ≤ j * b) :
    y * r ≤ b := by
  by_contra! e
  obtain ⟨j, hj⟩ := exists_nat_gt (x * r / (y * r - b))
  rw [div_lt_iff₀ (sub_pos.mpr e)] at hj
  let i := ⌊j * y / x⌋₊
  have hi : (i : ℝ) * x ≤ j * y := (le_div_iff₀ hx).mp (Nat.floor_le (by positivity))
  have hi' : j * y < (i + 1 : ℝ) * x := (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one _)
  linarith only [h i j hi, mul_le_mul_of_nonneg_right hi'.le hr, hj]

/-- The price of each of the two input registers is refunded. The
resulting charge is 1 − p per input and p for the output label. -/
theorem Carrier.le {w : J → Word m} {u v : J → U} {g : J → L}
    (h : Carrier w u v g) [Nonempty U] :
    size J ≤ theta54 ^ m * size L ^ price * (size U ^ 2) ^ (1 - price) := by
  classical
  have ht := theta_pos
  have hu := size_pos U
  by_cases hj : Nonempty J
  swap
  · have := not_nonempty_iff.mp hj
    simp only [size, card_eq_zero, Nat.cast_zero]
    positivity
  have hJ := size_pos J
  have : Nonempty L := hj.map g
  have hl := size_pos L
  have hu' := Real.log_nonneg (show 1 ≤ size U by exact_mod_cast (show 1 ≤ card U from card_pos))
  let B := (2 * log (size U) + m * log theta54 + price * log (size L) - log (size J)) / 2
  have aux (r : ℝ) (hr : r ∈ gains) : log (size U) * r ≤ B := by
    obtain ⟨hr, n, I, K, _, _, z, f, t, hk, hg⟩ := hr
    have hK : 0 < size K := by linarith
    have hi : 0 < size I := lt_of_lt_of_le (by positivity) hg
    apply amplify (Real.log_pos hk) hu' hr
    intro i j hij
    have hcard : card (Fin i → K) ≤ card (Fin j → U) := by
      have a : size K ^ i ≤ size U ^ j :=
        (Real.log_le_log_iff (by positivity) (by positivity)).mp (by simpa only [log_pow] using hij)
      simpa only [card_fun, card_fin] using (show card K ^ i ≤ card U ^ j by exact_mod_cast a)
    have y := (h.pow j).feed (t.pow i) hcard
    rw [size_fun, size_fun, size_fun, size_fun] at y
    have p := Real.log_le_log (by positivity) y
    have q := Real.log_le_log (by positivity) hg
    simp (disch := positivity) only [log_mul, log_rpow, log_pow,
      Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul] at p q
    dsimp only [B]
    linarith only [p, mul_le_mul_of_nonneg_left q (Nat.cast_nonneg i)]
  have k : log (size U) * price ≤ B := by
    rcases hu'.eq_or_lt with eq|lt
    · simpa only [← eq, zero_mul] using aux _ zero_mem
    rw [mul_comm, ← le_div_iff₀ lt]
    exact csSup_le ⟨_, zero_mem⟩ fun r hr => (le_div_iff₀ lt).mpr (by rw [mul_comm]; exact aux r hr)
  apply (Real.log_le_log_iff hJ (by positivity)).mp
  simp (disch := positivity) only [log_mul, log_rpow, log_pow,
    Nat.cast_ofNat]
  dsimp only [B] at k
  linarith only [k]

end Shannon.Four

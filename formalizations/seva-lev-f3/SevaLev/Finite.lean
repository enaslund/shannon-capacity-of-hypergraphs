module

public import SevaLev.Block

/-!
# Finite transfers

Choose independently a word of each cap and a cell and three free
trits per block. Projecting first to the outer cap and then to the
color cap proves the code property, including for repeated indices.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lev
open Filter Topology

variable {ι κ α : Type} [Fintype α] {H : Weak α} {n : ℕ}

lemma codeSizes_bdd (d : ∀ a, H a a a) (n : ℕ) : BddAbove (codeSizes H n) := by
  refine ⟨Fintype.card (Fin n → α), ?_⟩
  rintro _ ⟨ι, f, w, h, rfl⟩
  exact Fintype.card_le_of_injective w (h.injective d)

lemma attained [Nonempty α] (d : ∀ a, H a a a) (n : ℕ) :
    maximumSize H n ∈ codeSizes H n :=
  Nat.sSup_mem ⟨_, Unit, inferInstance, fun _ _ => Classical.arbitrary α,
    fun _ _ _ _ => ⟨rfl,rfl⟩, rfl⟩ (codeSizes_bdd d n)

lemma size_bound [Fintype ι] (d : ∀ a, H a a a) {w : ι → Fin n → α} (h : IsCode H w) :
    Fintype.card ι ≤ maximumSize H n :=
  le_csSup (codeSizes_bdd d n) ⟨_, inferInstance, w, h, rfl⟩

/-- Padding and concatenation turn every rate below capacity into an
eventual lower bound. The reverse inequality holds in every dimension. -/
theorem code_rate_tendsto [Nonempty α] (d : ∀ a, H a a a) :
    Tendsto (fun n => (maximumSize H n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 (capacity H)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases h : 1 ≤ b
    · filter_upwards [eventually_gt_atTop 0, eventually_large_codes h hb] with n hn e
      obtain ⟨ι, f, w, hw, hm⟩ := e
      apply lt_of_pow_lt_pow_left₀ n (by positivity)
      rw [Real.rpow_inv_natCast_pow (by positivity) hn.ne']
      exact hm.trans_le (Nat.cast_le.mpr (size_bound d hw))
    filter_upwards with n
    refine (lt_of_not_ge h).trans_le (Real.one_le_rpow ?_ (by positivity))
    let v := fun (_ : Unit) (_ : Fin n) => Classical.arbitrary α
    have hv : IsCode H v := fun _ _ _ _ => ⟨rfl, rfl⟩
    simpa using Nat.cast_le (α := ℝ) |>.mpr (size_bound d hv)
  · intro b hb
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨ι,f,w,hw,e⟩ := attained d n
    rw [e]
    exact lt_of_le_of_lt (le_csSup (rates_bounded d) ⟨n,hn,ι,f,w,hw,rfl⟩) hb

def readPair (w : ι → Fin (2*n) → F) (i : ι) (k : Fin n) : Pair :=
  (w i (finProdFinEquiv (0,k)), w i (finProdFinEquiv (1,k)))

private lemma readPair_code {w : ι → Fin (2*n) → F} (h : IsCode C3 w) :
    IsCode (paired C3) (readPair w) := by
  refine fun i j k e => h i j k ?_
  intro u
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m := 2) (n := n)).surjective u
  fin_cases a
  · exact (e b).1
  · exact (e b).2

abbrev Choice := Fin 7 × Triple

def inner (a : F) (t : Choice) := paint (retained t.1) a t.2

theorem inner_read {a b c : F} {s t u : Choice}
    (h : R (inner a s) (inner b t) (inner c u)) :
    C3 a b c ∧ (a = b → s = t ∧ t = u) := by
  have hit (a : F) (s : Choice) : kind (cell (inner a s)) ≠ 2 := by
    simpa only [inner, cell_paint] using retained_spec.2 s.1
  have inj {a b : F} {s t : Choice} (e : inner a s = inner b t) : s = t :=
    Prod.ext (retained_spec.1 (by simpa only [inner, cell_paint] using congrArg cell e))
      (congrArg Prod.fst e)
  have r := h.rainbow (hit _ _) (hit _ _) (hit _ _)
  simp only [inner, color_paint] at r
  exact ⟨r.1, fun e => ⟨inj (r.2 e).1, inj (r.2 e).2⟩⟩

/-- An eight-trit block, with three unrestricted trits and one of
seven cells for each pair of cap words. -/
def encode (w : ι → Fin (2*n) → F) (v : κ → Fin n → F)
    (a : (Fin n → Choice) × ι × κ) (j : Fin (8*n)) :=
  let p := finProdFinEquiv.symm j
  block (readPair w a.2.1 p.2) (inner (v a.2.2 p.2) (a.1 p.2)) p.1

theorem encode_code {w : ι → Fin (2*n) → F} {v : κ → Fin n → F}
    (hw : IsCode C3 w) (hv : IsCode C3 v) : IsCode L3 (encode w v) := by
  intro a b c h
  have q (i : Fin n) := block_read (s := readPair w a.2.1 i)
    (t := readPair w b.2.1 i) (u := readPair w c.2.1 i)
    (x := inner (v a.2.2 i) (a.1 i)) (y := inner (v b.2.2 i) (b.1 i))
    (z := inner (v c.2.2 i) (c.1 i))
    (fun j => by simpa only [encode, Equiv.symm_apply_apply] using h (finProdFinEquiv (j,i)))
  obtain ⟨p,r⟩ := readPair_code hw _ _ _ (fun i => (q i).1)
  have s (i : Fin n) := inner_read ((q i).2 (by rw [p]))
  obtain ⟨x,y⟩ := hv _ _ _ fun i => (s i).1
  exact ⟨Prod.ext (funext fun i => ((s i).2 (by rw [x])).1) (Prod.ext p x),
    Prod.ext (funext fun i => ((s i).2 (by rw [x])).2) (Prod.ext r y)⟩

theorem finite (n : ℕ) :
    189^n * maximumSize C3 (2*n) * maximumSize C3 n ≤ maximumSize L3 (8*n) := by
  obtain ⟨ι, f, w, hw, e⟩ := attained C3_diag (2*n)
  obtain ⟨κ, g, v, hv, d⟩ := attained C3_diag n
  rw [e,d,mul_assoc]
  simpa [Choice, Triple, Pair, F, Fintype.card_fun] using size_bound diag (encode_code hw hv)

private def encodeTwo (w : ι → Fin n → F) (a : (Fin n → F) × ι) (k : Fin (2*n)) : F :=
  let p := finProdFinEquiv.symm k
  if p.1 = (0 : Fin 2) then a.1 p.2 else w a.2 p.2 - a.1 p.2

theorem finite_two (n : ℕ) : 3^n * maximumSize C3 n ≤ maximumSize L3 (2*n) := by
  obtain ⟨ι, f, w, hw, e⟩ := attained C3_diag n
  rw [e]
  have test : ∀ a b c x y z : F, L3 x y z → L3 (a-x) (b-y) (c-z) →
      C3 a b c ∧ (a = b → x = y ∧ y = z) := by unfold L3 C3; decide +kernel
  have h : IsCode L3 (encodeTwo w) := by
    intro a b c q
    have t (i : Fin n) := test (w a.2 i) (w b.2 i) (w c.2 i) (a.1 i) (b.1 i) (c.1 i)
      (by simpa [encodeTwo] using q (finProdFinEquiv ((0 : Fin 2),i)))
      (by simpa [encodeTwo] using q (finProdFinEquiv ((1 : Fin 2),i)))
    obtain ⟨p,r⟩ := hw _ _ _ fun i => (t i).1
    exact ⟨Prod.ext (funext fun i => ((t i).2 (by rw [p])).1) p,
      Prod.ext (funext fun i => ((t i).2 (by rw [p])).2) r⟩
  simpa [F, Fintype.card_fun] using size_bound diag h

theorem transfer (a b k : ℕ) (hk : 0 < k)
    (h : ∀ n, a^n * maximumSize C3 n ^ b ≤ maximumSize L3 (k*n)) :
    a * capacity C3 ^ b ≤ capacity L3 ^ k := by
  refine le_of_tendsto ((code_rate_tendsto C3_diag).pow b |>.const_mul (a : ℝ)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨ι,f,w,hw,e⟩ := attained diag (k*n)
  have bound := h n
  rw [e] at bound
  have lp := zero_lt_one.trans_le (one_le_capacity diag)
  apply le_of_pow_le_pow_left₀ hn.ne' (pow_nonneg lp.le k)
  rw [mul_pow, ← pow_mul, mul_comm b n, pow_mul, Real.rpow_inv_natCast_pow (by positivity) hn.ne',
    ← pow_mul]
  exact le_trans (by exact_mod_cast bound : _ ≤ (Fintype.card ι : ℝ))
    (hw.card_le_capacity_pow diag (mul_pos hk hn))

theorem eight : 189 * capacity C3 ^ 3 ≤ capacity L3 ^ 8 := by
  refine transfer 189 3 8 (by decide) fun n => ?_
  obtain ⟨ι,f,w,hw,e⟩ := attained C3_diag n
  obtain ⟨v,hv⟩ := hw.concatenate (q := 2) (n := 2*n) le_rfl
  have b := size_bound C3_diag hv
  rw [Fintype.card_fun, Fintype.card_fin, ← e] at b
  rw [pow_succ, ← mul_assoc]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b)) (finite n)

theorem two : 3 * capacity C3 ≤ capacity L3 ^ 2 := by
  simpa using transfer 3 1 2 (by decide) (by simpa using finite_two)

/-!
## Extremal sizes as set cardinalities

The ordinary cap maximum is Mathlib's Roth number. For the restricted
progressions, we use the literal condition on x and d over ZMod 3.
-/

/-- Choose any two capsets, including empty sets. The set of encoded
words has exactly the size given by the block formula. -/
theorem blocks {n : ℕ} {U : Set (Fin (2*n) → ZMod 3)} {W : Set (Fin n → ZMod 3)}
    (hu : ThreeAPFree U) (hw : ThreeAPFree W) :
    ∃ s : Set (Fin (8*n) → ZMod 3), LevFree s ∧ s.ncard = 189^n * U.ncard * W.ncard := by
  classical
  have code {m} {X : Set (Fin m → ZMod 3)} (h : ThreeAPFree X) :
      IsCode C3 (fun x : X => x.val) :=
    (isCode_iff_threeAPFree _).mpr ⟨Subtype.val_injective, by simpa using h⟩
  let v : (Fin n → Choice) × U × W → Fin (8*n) → ZMod 3 :=
    encode (fun u => u.val) (fun w => w.val)
  obtain ⟨inj,free⟩ := (isCode_iff v).mp (encode_code (code hu) (code hw))
  refine ⟨Set.range v, free, ?_⟩
  rw [Set.ncard_range_of_injective inj, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  simp [Nat.card_eq_fintype_card, Choice, Triple, Pair, F, mul_assoc]

lemma size_lev (n : ℕ) : maximumSize L3 n = levNumber n := by
  classical
  unfold maximumSize levNumber
  congr 1
  ext k
  constructor
  · rintro ⟨ι, f, w, hw, rfl⟩
    let v : ι → Fin n → ZMod 3 := w
    obtain ⟨i,h⟩ := (isCode_iff v).mp hw
    exact ⟨_, h, by rw [Set.ncard_range_of_injective i, Nat.card_eq_fintype_card]⟩
  · rintro ⟨s, hs, rfl⟩
    let v : s → Fin n → ZMod 3 := Subtype.val
    refine ⟨s, inferInstance, v, (isCode_iff v).mpr ⟨Subtype.val_injective, ?_⟩, ?_⟩
    · simpa [v] using hs
    · rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

lemma size_cap (n : ℕ) : maximumSize C3 n = capNumber n := by
  classical
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨s,_,hc,h⟩ := addRothNumber_spec (Finset.univ : Finset (Fin n → ZMod 3))
    let v : s → Fin n → ZMod 3 := Subtype.val
    refine ⟨s, inferInstance, v, (isCode_iff_threeAPFree v).mpr
      ⟨Subtype.val_injective, ?_⟩, by rw [Fintype.card_coe, hc]; rfl⟩
    simpa [v] using h
  · rintro _ ⟨ι, f, w, hw, rfl⟩
    let v : ι → Fin n → ZMod 3 := w
    obtain ⟨i,h⟩ := (isCode_iff_threeAPFree v).mp hw
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_range_of_injective i,
      Set.ncard_eq_toFinset_card]
    exact ThreeAPFree.le_addRothNumber (by simpa using h) (Finset.subset_univ _)

theorem growth :
    Tendsto (fun n : ℕ => (levNumber n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 (capacity L3)) := by
  refine (code_rate_tendsto diag).congr ?_
  exact fun n => congrArg (fun m : ℕ => (m : ℝ) ^ (n⁻¹ : ℝ)) (size_lev n)

theorem large_sets {b : ℝ} (hb : 1 ≤ b) (h : b < capacity L3) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Set (Fin n → ZMod 3), LevFree s ∧ b ^ n < s.ncard := by
  apply (eventually_large_codes hb h).mono
  rintro n ⟨ι, f, w, hw, hsize⟩
  let v : ι → Fin n → ZMod 3 := w
  obtain ⟨i,hv⟩ := (isCode_iff v).mp hw
  refine ⟨Set.range v, hv, ?_⟩
  rwa [Set.ncard_range_of_injective i, Nat.card_eq_fintype_card]

end Shannon.Lev

module

public import Shannon.Basic

/-!
# Finite codes and limiting rates

Reflexivity bounds every rate by the alphabet size. The length-two
code gives the elementary bound directly. For convergence, concatenate
independent choices of a fixed good codeword and pad the remainder.
The gain over the target rate eventually pays for the padding.
-/

@[expose] public section
noncomputable section
namespace Shannon
open Filter Topology

variable {α ι : Type} {H : Weak α} {m n q : ℕ}

def sizes (H : Weak α) (n : ℕ) : Set ℕ :=
  {k | ∃ (ι : Type) (_ : Fintype ι) (w : ι → Fin n → α), IsCode H w ∧ Fintype.card ι = k}

/-- Maximum code size in dimension n. -/
def alpha (H : Weak α) (n : ℕ) := sSup (sizes H n)

/-- If diagonals are weak then a code never repeats a word. -/
theorem IsCode.injective {w : ι → Fin n → α} (hw : IsCode H w) (hd : ∀ a, H a a a) :
    Function.Injective w :=
  fun i j e => (hw i j j fun k => by rw [e]; exact hd _).1

lemma rates_bdd [Fintype α] (hd : ∀ a, H a a a) : BddAbove (rates H) := by
  classical
  refine ⟨(Fintype.card α : ℝ), ?_⟩
  rintro _ ⟨n, hn, ι, f, w, hw, rfl⟩
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [Real.rpow_inv_natCast_pow (by positivity) hn.ne']
  have h := Fintype.card_le_of_injective w (hw.injective hd)
  rw [Fintype.card_fun, Fintype.card_fin] at h
  exact_mod_cast h

/-- The three words with coordinate sum two. -/
theorem short_code : IsCode Cyclic3 (fun i : Fin 3 => ![i,2-i]) := by
  unfold IsCode Cyclic3
  decide

theorem sqrt_bound : Real.sqrt 3 ≤ capacity Cyclic3 := by
  have h := rates_bdd (H := Cyclic3) fun _ => .inl ⟨rfl, rfl⟩
  exact le_csSup h ⟨2, by decide, Fin 3, inferInstance, _, short_code, by
    rw [Real.sqrt_eq_rpow]; norm_num⟩

variable [Nonempty α]

theorem IsCode.concatenate {w : ι → Fin m → α} (hw : IsCode H w) (h : q * m ≤ n) :
    ∃ v : (Fin q → ι) → Fin n → α, IsCode H v := by
  let e : Fin q × Fin m ↪ Fin n := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb h)
  let v (x : Fin q → ι) := Function.extend e (fun i => w (x i.1) i.2)
    (fun _ => Classical.arbitrary α)
  have read (x) (i) (j) : v x (e (i, j)) = w (x i) j := e.injective.extend_apply _ _ _
  refine ⟨v, ?_⟩
  intro x y z h
  have h' (i) := hw (x i) (y i) (z i) (fun j => by simpa only [read] using h (e (i, j)))
  exact ⟨funext fun i => (h' i).1, funext fun i => (h' i).2⟩

theorem eventually_large_codes {b : ℝ} (hb : 1 ≤ b) (h : b < capacity H) :
    ∀ᶠ n : ℕ in atTop, ∃ (ι : Type) (_ : Fintype ι) (w : ι → Fin n → α),
      IsCode H w ∧ b ^ n < (Fintype.card ι : ℝ) := by
  have hr : (rates H).Nonempty :=
    ⟨_, 1, Nat.one_pos, Unit, inferInstance, fun _ _ => Classical.arbitrary α,
      fun _ _ _ _ => ⟨rfl,rfl⟩, rfl⟩
  obtain ⟨_, ⟨m, hm, ι, f, w, hw, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hr h
  have hp : 0 < b := one_pos.trans_le hb
  have gain := pow_lt_pow_left₀ hr hp.le hm.ne'
  rw [Real.rpow_inv_natCast_pow (by positivity) hm.ne'] at gain
  have hg := (one_lt_div (pow_pos hp m)).mpr gain
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (b ^ m) hg
  refine eventually_atTop.mpr ⟨k * m, fun n hn => ?_⟩
  obtain ⟨v, hv⟩ := hw.concatenate (Nat.div_mul_le_self n m)
  refine ⟨_, inferInstance, v, hv, ?_⟩
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hs := hk.trans_le (pow_le_pow_right₀ hg.le ((Nat.le_div_iff_mul_le hm).mpr hn))
  rw [div_pow, lt_div_iff₀ (by positivity)] at hs
  apply lt_of_le_of_lt (pow_le_pow_right₀ hb (Nat.lt_mul_div_succ n hm).le)
  rwa [pow_mul, pow_succ']

variable [Fintype α]

omit [Nonempty α] in
lemma sizes_bdd (hd : ∀ a, H a a a) (n : ℕ) : BddAbove (sizes H n) := by
  classical
  refine ⟨Fintype.card (Fin n → α), ?_⟩
  rintro _ ⟨ι,f,w,hw,rfl⟩
  exact Fintype.card_le_of_injective w (hw.injective hd)

omit [Fintype α] in
lemma one_mem_sizes (H : Weak α) (n : ℕ) : 1 ∈ sizes H n :=
  ⟨Unit, inferInstance, fun _ _ => Classical.arbitrary α, fun _ _ _ _ => ⟨rfl,rfl⟩,
    Fintype.card_unit⟩

lemma alpha_mem (hd : ∀ a, H a a a) (n : ℕ) : alpha H n ∈ sizes H n :=
  Nat.sSup_mem ⟨1,one_mem_sizes H n⟩ (sizes_bdd hd n)

/-- This supremum of finite rates is also the limit of the maximal rates. -/
theorem alpha_growth (hd : ∀ a, H a a a) :
    Tendsto (fun n : ℕ => (alpha H n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 (capacity H)) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    rcases lt_or_ge b 1 with h|h
    · refine .of_forall fun n => h.trans_le (Real.one_le_rpow ?_ (by positivity))
      exact_mod_cast (show 1 ≤ alpha H n from le_csSup (sizes_bdd hd n) (one_mem_sizes _ _))
    filter_upwards [eventually_large_codes h hb,eventually_gt_atTop 0] with n hn hpos
    obtain ⟨ι,f,w,hw,he⟩ := hn
    apply lt_of_pow_lt_pow_left₀ n (by positivity)
    rw [Real.rpow_inv_natCast_pow (by positivity) hpos.ne']
    exact he.trans_le (Nat.cast_le.mpr
      (le_csSup (sizes_bdd hd n) (show Fintype.card ι ∈ sizes H n from ⟨ι,f,w,hw,rfl⟩)))
  · intro b hb
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine lt_of_le_of_lt (le_csSup (rates_bdd hd) ?_) hb
    obtain ⟨ι,f,w,hw,e⟩ := alpha_mem hd n
    exact ⟨n,hn,ι,f,w,hw, by rw [e]⟩

end Shannon

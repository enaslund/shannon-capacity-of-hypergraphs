module

public import Shannon.Capacity

@[expose] public section

/-!
# From a strict capacity bound to codes in every large dimension

Repeating a block of length m loses at most m positions to padding.
The exponential gain over the proposed rate eventually pays for them.
-/

namespace Shannon
open Filter

variable {α ι : Type} [Nonempty α] {H : Weak α} {m n q : ℕ}

/-- Concatenate q independent choices of a codeword and pad to length n. -/
theorem IsCode.concatenate {w : ι → Fin m → α} (hw : IsCode H w) (h : q*m ≤ n) :
    ∃ v : (Fin q → ι) → Fin n → α, IsCode H v := by
  let e : Fin q × Fin m ↪ Fin n := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb h)
  let v (x : Fin q → ι) := Function.extend e (fun i => w (x i.1) i.2)
    (fun _ => Classical.arbitrary α)
  have read (x) (i) (j) : v x (e (i,j)) = w (x i) j := e.injective.extend_apply _ _ _
  refine ⟨v,?_⟩
  intro x y z h
  have h' (i) := hw (x i) (y i) (z i) (fun j => by simpa only [read] using h (e (i,j)))
  exact ⟨funext fun i => (h' i).1,funext fun i => (h' i).2⟩

theorem eventually_large_codes {b : ℝ} (hb : 1 ≤ b) (h : b < capacity H) :
    ∀ᶠ n : ℕ in atTop, ∃ (ι : Type) (f : Fintype ι) (w : ι → Fin n → α),
      IsCode H w ∧ b^n < (@Fintype.card ι f : ℝ) := by
  obtain ⟨_,⟨m,hm,ι,f,w,hw,rfl⟩,hr⟩ :=
    exists_lt_of_lt_csSup (s := rates H) ⟨1,one_mem_rates H⟩ h
  have hp : 0 < b := one_pos.trans_le hb
  have gain := pow_lt_pow_left₀ hr hp.le hm.ne'
  rw [Real.rpow_inv_natCast_pow (by positivity) hm.ne'] at gain
  have hg := (one_lt_div (pow_pos hp m)).mpr gain
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (b^m) hg
  refine eventually_atTop.mpr ⟨k*m,fun n hn => ?_⟩
  obtain ⟨v,hv⟩ := hw.concatenate (Nat.div_mul_le_self n m)
  refine ⟨_,inferInstance,v,hv,?_⟩
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have hs := hk.trans_le (pow_le_pow_right₀ hg.le ((Nat.le_div_iff_mul_le hm).mpr hn))
  rw [div_pow,lt_div_iff₀ (by positivity)] at hs
  apply lt_of_le_of_lt (pow_le_pow_right₀ hb (Nat.lt_mul_div_succ n hm).le)
  rwa [pow_mul,pow_succ']

end Shannon

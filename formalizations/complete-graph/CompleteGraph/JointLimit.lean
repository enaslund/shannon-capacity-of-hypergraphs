module

public import CompleteGraph.FiniteWords

@[expose] public section

/-!
# Joint growth of word length and alphabet size

There is no restriction on the relative speeds of the two limits. The
diagonal and the maximum over all alphabets give two further descriptions
of the uniform sunflower constant.
-/

noncomputable section
namespace Shannon.Complete
open Filter Real

variable {n d : ℕ}

/-- One can always relabel the letters independently at each coordinate. -/
theorem alpha_stable (hn : M₃ d ≤ n) (m : ℕ) : alpha m d ≤ alpha n d := by
  classical
  obtain ⟨ι,f,w,hw,e⟩ := alpha_attained m d
  have hc : Fintype.card ι ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin,← e]
    exact (alpha_le_M₃ m d).trans hn
  let W (j : Fin d) (i : ι) := w i j
  let rename (j : Fin d) : Set.range (W j) ↪ Fin n :=
    Classical.choice (Function.Embedding.nonempty_of_card_le ((Fintype.card_range_le _).trans hc))
  let v (i : ι) (j : Fin d) := rename j (Set.rangeFactorization (W j) i)
  have eq (i k : ι) (j : Fin d) : v i j = v k j ↔ w i j = w k j := by
    unfold v
    rw [(rename j).injective.eq_iff,Subtype.ext_iff]
    rfl
  rw [e]
  apply card_le_alpha (w := v)
  exact fun i j k h => hw i j k fun c => by simpa only [K,ne_eq,eq] using h c

lemma alphaRate_le {m : ℕ} (h : m ≤ n) (d : ℕ) :
    alphaRate m d ≤ alphaRate n d :=
  rpow_le_rpow (by positivity) (by exact_mod_cast alpha_mono h d) (by positivity)

theorem rate_le_uniform (n d : ℕ) : alphaRate n d ≤ uniformRate d :=
  rpow_le_rpow (by positivity) (by exact_mod_cast alpha_le_M₃ n d) (by positivity)

/-- Once the two parameters are large, the estimate holds for all
pairs of lengths and alphabet sizes beyond these thresholds. -/
theorem joint_limit :
    Tendsto (fun nd : ℕ × ℕ => (alphaRate nd.1 nd.2 : EReal)) atTop (nhds c₃) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    rw [c₃_eq,lt_iSup_iff] at ha
    obtain ⟨m,hm⟩ := ha
    obtain ⟨d,hd⟩ := eventually_atTop.mp
      ((EReal.tendsto_coe.mpr (alpha_limit (m+1))).eventually_const_lt hm)
    filter_upwards [eventually_ge_atTop (m+1,d)] with p hp
    exact (hd p.2 hp.2).trans_le (EReal.coe_le_coe (alphaRate_le hp.1 _))
  · intro a ha
    obtain ⟨d,hd⟩ := eventually_atTop.mp (tendsto_M₃.eventually_lt_const ha)
    filter_upwards [eventually_ge_atTop (0,d)] with p hp
    exact (EReal.coe_le_coe (rate_le_uniform _ _)).trans_lt (hd p.2 hp.2)

theorem diagonal_limit :
    Tendsto (fun d => (alphaRate d d : EReal)) atTop (nhds c₃) :=
  by simpa only [Function.comp_def] using joint_limit.comp (tendsto_atTop_diagonal (α := ℕ))

theorem growing_limit (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) :
    Tendsto (fun d => (alphaRate (n d) d : EReal)) atTop (nhds c₃) := by
  have h : Tendsto (fun d => (n d, d)) atTop atTop := by
    refine tendsto_atTop.mpr ?_
    rintro ⟨i,j⟩
    filter_upwards [hn.eventually (eventually_ge_atTop i),eventually_ge_atTop j] with d hi hj
    exact ⟨hi,hj⟩
  simpa only [Function.comp_def] using joint_limit.comp h

/-- At each length first optimize over all finite alphabets, then take roots. -/
theorem maximum_limit :
    Tendsto (fun d => (alphaRate (M₃ d) d : EReal)) atTop (nhds c₃) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [diagonal_limit.eventually_const_lt ha] with d hd
    refine hd.trans_le (EReal.coe_le_coe ?_)
    exact rpow_le_rpow (by positivity) (by exact_mod_cast alpha_stable le_rfl d) (by positivity)
  · intro a ha
    filter_upwards [tendsto_M₃.eventually_lt_const ha] with d hd
    exact (EReal.coe_le_coe (rate_le_uniform _ _)).trans_lt hd

end Shannon.Complete

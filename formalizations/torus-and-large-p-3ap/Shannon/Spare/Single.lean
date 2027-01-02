module

public import Shannon.Spare.Price

@[expose] public section

/-!
# The one-interval formula
-/

namespace Shannon.Probe.Mask
noncomputable section
open Set MeasureTheory Alphabet Jet

def gain (f : ℝ) := f-f^2/(4-6*f)

set_option maxHeartbeats 1500000 in
lemma one_step {f : ℝ} (hf : f ∈ Ioc (0:ℝ) 0.4) (w : ℕ → ℝ) :
    extra f [⟨f,1-3*f/2,1⟩] w = (3+gain f)*w 1 := by
  have h₀ := hf.1
  have h₁ := hf.2
  norm_num [extra,Probe.spare,total,len,data,Jet.stop,Step.sum,Step.span,
    Step.start,shift,prim,above,anchor,flat]
  repeat (split <;> try linarith)
  have hb : 0 < 1-3*f/2 := by linarith
  have hd : 0 < 2-3*f := by linarith
  rw [gain, show 4-6*f = 2*(2-3*f) by ring]
  field_simp
  ring

theorem price [regime : Policy] (V : Prices) {D : Extension} {f : ℝ}
    (hl : 2*D.e ≤ D.l) (hf : f ∈ Ioc (0:ℝ) 0.4) :
    1 + D.e*((gain f-3*(2*V.val (interval f)-1))/(2*V.val (interval f))) ≤
      2*V.pay full (arcs D.l (D.U+D.e) (D.U+D.e)) := by
  have hp : 0 < V.val (interval f) := by linarith [V.interval_lower hf.1.le]
  have h := Stripe.price V hl hf.1 hf.2 (L := [⟨f,1-3*f/2,1⟩]) (by
    simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨by dsimp; linarith [hf.2],by norm_num⟩)
    (fun n => 1/(2*V.val (interval f))^n) (fun _ => le_rfl)
  rw [one_step hf, pow_one, Stripe.rate, le_div_iff₀ D.he] at h
  field_simp at h ⊢
  linarith only [h]

end
end Shannon.Probe.Mask

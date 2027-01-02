module

public import Shannon.CubeVolume

@[expose] public section

namespace Shannon.Cube
noncomputable section
open Set

def factor (r : ℝ) : ℤ := if r < 2/3 then 1 else -2
def path (r : ℝ) := if r < 2/3 then r else 2-2*r
def valid (r : ℝ) (X : UnitAddCircle × Pair) :=
  r ∈ Ioo (-1/3 : ℝ) (7/6) ∧ angle r = X.1 ∧ factor r • X.2 ∈ D (path r)

lemma decode {X} (h : X ∈ body) : ∃ r, valid r X := by
  rcases h with ⟨r,⟨a,b⟩,e,f⟩|⟨r,⟨a,b⟩,e,f⟩
  · exact ⟨r,⟨a,by linarith⟩,e, by simpa [factor,path,b] using f⟩
  · exact ⟨r,⟨by linarith,b⟩,e, by simpa [factor,path,a.not_gt] using f⟩

lemma first {r s t} {X Y Z} (a : valid r X) (b : valid s Y) (c : valid t Z)
    (e : X + Z = Y + Y) (h : r ≤ s) (h' : t ≤ s) : r = s ∧ t = s := by
  by_contra hn
  obtain ⟨⟨a₁,a₂⟩,ea,ha⟩ := a
  obtain ⟨⟨b₁,b₂⟩,eb,hb⟩ := b
  obtain ⟨⟨c₁,c₂⟩,ec,hc⟩ := c
  have eh : s+s-(r+t) = 2 := angle_wrap (by
      by_contra! he
      exact hn ⟨by linarith,by linarith⟩) (by linarith)
    (by rw [map_sub,map_add,map_add,ea,eb,ec,sub_eq_zero]; exact congrArg Prod.fst e.symm)
  simp only [factor,path,ite_eq_left (show r < 2/3 by linarith),one_smul] at ha
  simp only [factor,path,ite_eq_right (show ¬s < 2/3 by linarith)] at hb
  simp only [factor,path,ite_eq_left (show t < 2/3 by linarith),one_smul] at hc
  obtain ⟨i,hi,ei⟩ := ha
  obtain ⟨j,hj,ej⟩ := hb
  obtain ⟨k,hk,ek⟩ := hc
  apply Shape.zero_sum hi hk hj (by unfold y; linarith)
  have e₂ : X.2 + Z.2 = Y.2 + Y.2 := congrArg Prod.snd e
  rw [ei,ek,ej,e₂,neg_smul,two_zsmul,add_neg_cancel]

/-- The endpoint ambiguity after taking both lifts is killed by doubling.
This suffices on every translate of an odd grid. -/
theorem remove {ι : Type} [Fintype ι] [Nonempty ι]
    (w : ι → UnitAddCircle × Pair) (hw : ∀ i, w i ∈ body) :
    ∃ j, ∀ i k, w i + w k = w j + w j → w i + w i = w k + w k := by
  classical
  choose r hr using fun i => decode (hw i)
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  let S := Finset.univ.filter (fun i => r i = r m)
  have : Nonempty S := ⟨⟨m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩⟩
  have hS (i : S) := (Finset.mem_filter.mp i.property).2
  obtain ⟨j,hj⟩ := p.remove (y (path (r m))) (fun i : S => factor (r m) • (w i).2)
    (fun i => by rw [← hS i]; exact (hr i).2.2)
  refine ⟨j,fun i k e => ?_⟩
  have upper (a) : r a ≤ r j := (hm a (Finset.mem_univ a)).trans_eq (hS j).symm
  obtain ⟨hi,hk⟩ := first (hr i) (hr j) (hr k) e (upper i) (upper k)
  have eq : factor (r m) • (w i).2 = factor (r m) • (w k).2 := by
    apply hj ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi.trans (hS j)⟩⟩
      ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ k,hk.trans (hS j)⟩⟩
    simp only [← smul_add]
    exact congrArg (factor (r m) • ·) (congrArg Prod.snd e)
  apply Prod.ext
  · simp only [Prod.fst_add,← (hr i).2.1,← (hr k).2.1,hi,hk]
  · simp only [Prod.snd_add]
    unfold factor at eq
    split at eq
    · simp only [one_smul] at eq
      rw [eq]
    · simpa only [neg_smul,two_zsmul,neg_inj] using eq

end
end Shannon.Cube

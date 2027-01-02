module

public import Shannon.PlaneArea
public import Shannon.Offers
public import Shannon.TorusInterval

@[expose] public section

/-!
# Columns of the auxiliary planes

At a fixed first letter the ordinary column is a translated arc.
In a high column we keep two arcs, leaving the question of their
joint price to a separate argument.
-/

namespace Shannon
noncomputable section
open Set MeasureTheory Alphabet

def arcs (l a b : ℝ) := band (l/2) (a/2) ∪ band 1 (1+b/2)

lemma arcs_open (l a b) : IsOpen (arcs l a b) :=
  (band_open _ _).union (band_open _ _)

namespace Shape
variable (p : Shape)

def baseArc (q : ℝ) := (fun r => r+angle (p.a*q/2)) ⁻¹' band 0 (p.width q)
def offset (q : ℝ) := (p.ht q-p.a+p.a*q)/2
def wing (q : ℝ) := (fun r => r+angle (p.offset q)) ⁻¹'
  arcs (p.ell (p.ht q)) (p.ht q) (min (p.ht q) p.M)

def slice (q : ℝ) : Set UnitAddCircle :=
  {r | (q < p.A+1 ∧ r ∈ p.baseArc q) ∨ (p.A+1 < q ∧ r ∈ p.wing q)}

lemma slice_open : IsOpen {x : ℝ × UnitAddCircle | x.2 ∈ p.slice x.1} := by
  have hb := open_band_family (l := fun _ : ℝ => 0) (u := p.width)
    continuous_const (by unfold width; fun_prop)
  have h₁ := open_band_family (l := fun q => p.ell (p.ht q)/2) (u := fun q => p.ht q/2)
    (by unfold ell ht; fun_prop) (by unfold ht; fun_prop)
  have h₂ := open_band_family (l := fun _ : ℝ => 1) (u := fun q => 1+min (p.ht q) p.M/2)
    continuous_const (by unfold ht; fun_prop)
  have hc : Continuous (fun x : ℝ × UnitAddCircle => (x.1,x.2+angle (p.a*x.1/2))) := by fun_prop
  have hd : Continuous (fun x : ℝ × UnitAddCircle => (x.1,x.2+angle (p.offset x.1))) := by
    unfold offset ht
    fun_prop
  exact ((isOpen_lt continuous_fst (continuous_const (y := p.A+1))).inter
    (hb.preimage hc)).union ((isOpen_lt continuous_const continuous_fst).inter
    ((h₁.union h₂).preimage hd))

lemma slice_at (q) : IsOpen (p.slice q) := p.slice_open.preimage
  (continuous_const.prodMk continuous_id)

lemma digit {x q : ℝ} (hq : q ∈ Ioo (p.start x) (min x p.top))
    {r} (hr : r ∈ p.slice q) :
    ∃ d, p.Wide x d ∧ d.q = q ∧ p.point d = (angle q,r) := by
  have hpt (s z : ℝ) (he : angle s = r+angle (p.a*q/2)) :
      p.point ⟨q,s,z⟩ = (angle q,r) := Prod.ext rfl (by
    simp only [point,map_sub,he,add_sub_cancel_right])
  rcases hr with ⟨hl,s,⟨ha,hb⟩,he⟩|⟨hl,hi⟩
  · refine ⟨⟨q,s,s⟩,.inl ⟨⟨hq.1,?_⟩,ha,hb⟩,rfl,hpt _ _ he⟩
    change q < min p.A (x-1)+1
    rw [← sub_lt_iff_lt_add]
    exact lt_min (by linarith) (by linarith [(lt_min_iff.mp hq.2).1])
  have ha (t : ℝ) (he : angle t = r+angle (p.offset q)) :
      angle (t-p.offset q+p.a*q/2) = r+angle (p.a*q/2) := by
    rw [map_add,map_sub,he,add_sub_cancel_right]
  rcases hi with ⟨t,⟨ht,hk⟩,he⟩|⟨t,⟨ht,hk⟩,he⟩
  · have hn : 0 ≤ p.ell (p.ht q) := le_max_left _ _
    refine ⟨⟨q,_,2*t⟩,.inr ⟨⟨hl,hq.2⟩,?_,?_,.inl ⟨?_,?_⟩⟩,rfl,hpt _ _ (ha _ he)⟩
    all_goals dsimp [offset]; linarith
  · have hs : 2*t-2 < min (p.ht q) p.M := by linarith
    refine ⟨⟨q,_,2*t-2⟩,.inr ⟨⟨hl,hq.2⟩,?_,(lt_min_iff.mp hs).1,
      .inr ⟨(lt_min_iff.mp hs).2,?_⟩⟩,rfl,hpt _ _ (ha _ he)⟩
    all_goals dsimp [offset]; linarith

lemma high_sub (q) : p.high q ⊆ p.wing q := by
  have h : p.U (p.ht q) ≤ p.ht q := min_le_left _ _
  rintro _ (⟨t,⟨a,b⟩,rfl⟩|⟨t,⟨a,b⟩,rfl⟩)
  · exact .inl ⟨t+p.offset q,⟨by unfold offset; linarith,by unfold offset; linarith⟩,map_add ..⟩
  have hh := min_le_min_right p.M h
  exact .inr ⟨t+p.offset q,⟨by unfold offset; linarith,by unfold offset; linarith⟩,map_add ..⟩

def readZ (q : ℝ) (r : UnitAddCircle) := rep 0 (2 • (r+angle (p.offset q)))

lemma z_eq {q r} (h : r ∈ p.high q) (hq : q ∈ Ioo (p.A+1) p.top) :
    ∃ s, p.Lift (p.ht q) s (p.readZ q r) ∧ angle s = r+angle (p.a*q/2) := by
  obtain ⟨d,hd,he⟩ : (angle q,r) ∈ p.region p.top := by
    rw [region_eq,min_self]
    exact .inr ⟨q,hq,rfl,h⟩
  have hi : d.q = q := by
    have hs := min_eq_left (show p.A ≤ p.top-1 by linarith [p.first_range.1])
    have a := hd.bounds
    rw [show p.start p.top = p.A from hs] at a
    exact angle_inj (by linarith [a.2.1,hq.1]) (by linarith [a.1,hq.2,p.first_range.2])
      (congrArg Prod.fst he)
  have hd := (hd.resolve_left fun l => by linarith [l.bounds.2.1,hq.1]).2
  rw [hi] at hd
  have hw : angle d.s = r+angle (p.a*q/2) := by
    have hk : angle (d.s-p.a*d.q/2) = r := congrArg Prod.snd he
    rwa [hi,map_sub,sub_eq_iff_eq_add] at hk
  refine ⟨d.s,?_,hw⟩
  have hv : 2 • (r + angle (p.offset q)) = angle d.z := by
    rw [two_smul,show r = angle (d.s-p.a*q/2) by rw [map_sub,hw,add_sub_cancel_right],←map_add,←map_add]
    rw [show d.s-p.a*q/2+p.offset q+(d.s-p.a*q/2+p.offset q) =
      2*d.s+(p.ht q-p.a) by unfold offset; ring, map_add,hd.signed,←map_add]
    ring_nf
  rw [readZ,hv,rep_angle ⟨hd.1,by linarith [hd.bounds.2.1,p.ht_lt hq.1]⟩]
  exact hd

end Shape
end
end Shannon

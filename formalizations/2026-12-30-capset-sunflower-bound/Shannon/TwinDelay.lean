module

public import Shannon.TwinMatch

@[expose] public section

/-!
# A repeated insertion row costs no discount
-/

noncomputable section
namespace Shannon.Layer.Active.Chain.Twin
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r k : ℕ} {g : ℝ}


omit [Finite E] in
lemma eq_on {a b : Form E} {U T : Space E} (q : ¬ hit (a+b) U) (e : T ≤ U) :
    hit a T ↔ hit b T := by
  have m (x) (hx : x ∈ T) : a x = b x :=
    add_right_cancel ((show a x + b x = 0 from miss q (e hx)).trans (double _).symm)
  rw [hit_iff,hit_iff]
  exact ⟨fun ⟨x,hx,t⟩ => ⟨x,hx,(m x hx).symm.trans t⟩,fun ⟨x,hx,t⟩ => ⟨x,hx,(m x hx).trans t⟩⟩

def hold (L : β → Flag E) (s : Finset β) (a b : Form E) :=
  keep L (keep L s (front a)) (missed b)

omit [Finite E] in
lemma hold_left (L : β → Flag E) (s : Finset β) (a b : Form E) :
    hold L s a b ⊆ keep (fun i => cut a (L i)) (keep L s (front a)) (missed b) := by
  intro i hi
  exact kept.mpr ⟨(kept.mp hi).1,fun e => (kept.mp hi).2 ((show hit b _ from e).mono inf_le_left)⟩

omit [Finite E] in
lemma hold_right (L : β → Flag E) (s : Finset β) (a b : Form E) :
    hold L s a (a+b) ⊆ keep (fun i => cut a (L i)) (keep L s (front a)) (missed b) := by
  intro i hi
  refine kept.mpr ⟨(kept.mp hi).1,?_⟩
  rw [missed,← eq_on (a := a) (b := b) (U := (L i).2) (kept.mp hi).2 (T := (cut a (L i)).2) inf_le_left]
  exact fun e => e inf_le_right

variable {a b : Form E}

lemma apart (h : Above (d+1) G L s m) (g : Symm G)
    (ht : t ⊆ survivors L s a b) (hu : u ⊆ keep L m (one a b)) :
    let X := hold L s a (a+b)
    let Y := hold L s a b
    let Z := t ∪ u
    Apart G X (X ∪ (Y ∪ Z)) (Y ∪ Z) := by
  intro X Y Z
  let f := after_one h a
  let R := keep (fun i => cut a (L i)) (keep L s (front a)) (missed b)
  have py : Y ⊆ R := hold_left _ _ _ _
  have px : X ⊆ R := hold_right _ _ _ _
  have um : u ⊆ m := hu.trans (subset _ _ _)
  have nz : Apart G X Z (R ∪ Z) := by
    intro i j k hi hj hk e
    obtain ⟨rk,_⟩ := (f.attach g ht um).pair (px hi) hj hk e
    rcases Finset.mem_union.mp hj with tj|uj
    · have sep := f.flags.separate e (.inr (px hi)) (.inl (ht tj)) (.inr rk)
      have bad {i} (x : i ∈ survivors L s a b) (y : i ∈ R) :=
        (kept.mp y).2 ((show hit b (cut a (L i)).1 from (kept.mp x).2).mono
          (f.flags.dims (kept.mp x).1).1)
      exact sep.elim (fun z => bad z.1 (px hi)) (fun z => bad (ht tj) z.2.1)
    have si := (kept.mp (kept.mp hi).1).1
    have sk := (kept.mp (kept.mp rk).1).1
    rcases h.pair (um uj) (Finset.mem_union_left _ si) (Finset.mem_union_left _ sk)
      (.inl (g.swap e)) with ⟨rfl,rfl⟩|⟨_,_,q,_⟩
    · exact h.dis si (um uj)
    have eq := eq_on (a := a) (b := b) (kept.mp hi).2 (q.trans (h.flags.dims si).1)
    exact (kept.mp (hu uj)).2.elim (fun y => y.1 (eq.mpr y.2)) (fun y => y.2 (eq.mp y.1))
  have xm : X ⊆ keep L s (front b) := by
    intro i hi
    have si := (kept.mp (kept.mp hi).1).1
    exact kept.mpr ⟨si,(eq_on (a := a) (b := b) (kept.mp hi).2 (h.flags.dims si).1).mp
      (kept.mp (kept.mp hi).1).2⟩
  have ym : Y ⊆ keep L s (missed b) := fun _ hi =>
    kept.mpr ⟨(kept.mp (kept.mp hi).1).1,(kept.mp hi).2⟩
  have sub : X ∪ (Y ∪ Z) ⊆ R ∪ Z :=
    Finset.union_subset (px.trans Finset.subset_union_left) (Finset.union_subset_union_left py)
  intro i j k hi hj hk e
  rcases Finset.mem_union.mp hk with ky|kz
  swap
  · exact nz hi kz (sub hj) (g.swap (g.rot (g.rot e)))
  have p : j ∈ keep L s (front b) ∨ j ∈ keep L s (missed b) := by
    rcases Finset.mem_union.mp hj with jx|jyz
    · exact .inl (xm jx)
    rcases Finset.mem_union.mp jyz with jy|jz
    · exact .inr (ym jy)
    exact (nz hi jz (Finset.mem_union_left _ (py ky)) e).elim
  have sep := h.flags.separate e (.inl (xm hi)) p (.inr (ym ky))
  have bad {i} (x : i ∈ keep L s (front b)) (y : i ∈ keep L s (missed b)) :=
    (kept.mp y).2 ((show hit b (L i).1 from (kept.mp x).2).mono (h.flags.dims (kept.mp x).1).1)
  exact sep.elim (fun z => bad z.2.2 (ym ky)) (fun z => bad (xm hi) z.1)

lemma refund (V : Global cap) (hd : 6 ≤ d+1) (h : Above (d+1) G L s m) (hg : Symm G)
    (p : Scope (some k) G L s) (hw : ∀ i, 0 ≤ w i)
    (ht : t ⊆ survivors L s a b) (hu : u ⊆ keep L m (one a b)) (val : Flat E k V (d+1) g) :
    cost V G w (t ∪ u) + ((normalRate V) / den (d+1) * (∑ i ∈ hold L s a b, w i) +
      g * ∑ i ∈ hold L s a (a+b), w i) ≤
      cost V G w (keep (fun i => cut a (L i)) (keep L s (front a)) (missed b) ∪ (t ∪ u)) := by
  let f := after_one h a
  have q := p.front h.flags a (subset L s (front a)) (fun _ hi => (kept.mp hi).2)
  have hy := hold_left L s a b
  have hx := hold_right L s a b
  have sub := hx.trans (subset _ _ _)
  have e := ((f.attach hg ht (hu.trans (subset _ _ _))).sub hy).normal_charge V hg hw hd
    (f.flags.sub (hy.trans (subset _ _ _)))
  have sep := apart h hg ht hu
  rw [← add_assoc,add_comm]
  exact (add_le_add (val (f.flags.sub sub) (q.sub sub) hw) e).trans
    (sum_cost V hw (hx.trans Finset.subset_union_left) (Finset.union_subset_union_left hy) hg
      (fun _ _ _ x y z => sep x (Finset.mem_union_left _ y) z)
      (fun _ _ _ x y z t => sep z (Finset.mem_union_right _ x) y (hg.rot (hg.rot t))))

end Shannon.Layer.Active.Chain.Twin

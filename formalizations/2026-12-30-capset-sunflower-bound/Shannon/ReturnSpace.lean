module

public import Shannon.MarkedReduction

@[expose] public section

/-!
# Cuts of a flag and its companion space
-/

noncomputable section
namespace Shannon.Layer.Active.Return
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r k : ℕ} {g : ℝ}


variable {a b r : Form E} {K J N : Space E} {X Y : Flag E}

omit [Finite E] in
lemma orth (h : hit a K) (e : ¬ hit b (K ⊓ a.ker)) (g : hit b K) : ¬hit (a+b) K := by
  obtain ⟨x,hx,ex⟩ := hit_iff.mp h
  have all (y : E) (hy : y ∈ K) : b y = a y * b x := by
    have t : b (y+a y • x) = 0 := miss e (Submodule.mem_inf.mpr
      ⟨K.add_mem hy (K.smul_mem _ hx),by simp [LinearMap.mem_ker,ex,double]⟩)
    change b (y+a y • x) = 0 at t
    rw [map_add,map_smul,smul_eq_mul] at t
    exact add_right_cancel (t.trans (double _).symm)
  have t : b x = 1 := by
    apply (show b x = 0 ∨ b x = 1 from (show ∀ v : F, v=0 ∨ v=1 by decide) _).resolve_left
    intro q
    exact g fun y hy => show b y = 0 by rw [all y hy,q,mul_zero]
  exact fun f => f fun y hy => show a y + b y = 0 by rw [all y hy,t,mul_one,double]

omit [Finite E] in
lemma exchange (h : hit a K) (e : hit b (K ⊓ a.ker)) : hit a (K ⊓ b.ker) := by
  by_contra no
  have s := orth (e.mono inf_le_left) no h
  obtain ⟨x,hx,ex⟩ := hit_iff.mp e
  have p : b x + a x = 0 := miss s hx.1
  rw [ex,show a x=0 from hx.2,add_zero] at p
  exact one_ne_zero p

omit [Finite E] in
lemma cut_join (h : hit a (J ⊓ K)) :
    (J ⊔ K) ⊓ a.ker = J ⊓ a.ker ⊔ K ⊓ a.ker := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  obtain ⟨x,hx,ex⟩ := hit_iff.mp h
  intro v hv
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (Submodule.mem_inf.mp hv).1
  have e : a y + a z = 0 := (map_add a y z).symm.trans (Submodule.mem_inf.mp hv).2
  refine Submodule.mem_sup.mpr ⟨y+a y • x,Submodule.mem_inf.mpr ⟨J.add_mem hy
    (J.smul_mem _ hx.1),?_⟩,z+a y • x,Submodule.mem_inf.mpr ⟨K.add_mem hz
    (K.smul_mem _ hx.2),?_⟩,?_⟩
  · simp [LinearMap.mem_ker,ex,double]
  · simp [LinearMap.mem_ker,ex,add_comm (a z),e]
  · rw [add_add_add_comm,double,add_zero]

lemma flat (h : N ≤ K) (dN : Module.finrank F N = d) (dK : Module.finrank F K = d+1)
    (ha : hit a K) (hn : ¬hit a N) : K ⊓ a.ker = N :=
  (Submodule.eq_of_le_of_finrank_eq (le_inf h (miss hn)) (dN.trans (rank_cut ha dK).symm)).symm

lemma seen (h : N ≤ K) (dN : Module.finrank F N = d) (dK : Module.finrank F K = d+1)
    (ha : hit a K) (hb : hit b (K ⊓ a.ker)) : hit a N ∨ hit b N := by
  by_cases e : hit a N
  · exact .inl e
  exact .inr ((flat h dN dK ha e) ▸ hb)

structure Side (r : Form E) (K : Space E) (X Y : Flag E) : Prop where
  sub : X.1 ≤ K
  alive : hit r X.2
  floor : Y.1 = X.2 ⊓ r.ker
  top : Y.2 = (X.2 ⊔ K) ⊓ r.ker

omit [Finite E] in
lemma Side.cut (p : Side r K X Y) (hx : X.1 ≤ X.2) (ha : hit a X.1) (hy : hit a Y.1) :
    Side r (K ⊓ a.ker) (Active.cut a X) (Active.cut a Y) := by
  rw [p.floor] at hy
  refine ⟨inf_le_inf_right _ p.sub,exchange p.alive hy,?_,?_⟩
  · simp only [Active.cut,p.floor,inf_right_comm]
  · change Y.2 ⊓ a.ker = (X.2 ⊓ a.ker ⊔ K ⊓ a.ker) ⊓ r.ker
    rw [p.top,inf_right_comm,cut_join (ha.mono (le_inf hx p.sub))]

lemma Side.zero (p : Side r K X Y) (u : Dims 0 X) (dk : Module.finrank F K = 1)
    (hr : hit r K) (ha : hit a K) (hx : hit a X.2) (hy : hit a Y.2) : False := by
  have one {D : Space E} (hD : Module.finrank F D = 1) (s : hit r D) (t : hit a D) :
      D ≤ (r+a).ker := by
    apply miss
    refine orth s ?_ t
    rw [flat (N := ⊥) bot_le (finrank_bot _ _) hD s (fun h => h bot_le)]
    exact fun h => h bot_le
  apply hy
  rw [p.top]
  intro v hv
  have q : r v + a v = 0 := sup_le (one u.2.2 p.alive hx) (one dk hr ha) hv.1
  rwa [show r v = 0 from hv.2,zero_add] at q

end Shannon.Layer.Active.Return

module

public import Shannon.MarkedGates
public import Shannon.ShortArms

@[expose] public section

/-!
# How a returning flag survives a cut

A returning flag carries a vector and a second linear form. Its
incidences with the surviving flags are described by `Side` and
`Ride`. The structure `Pack` records the constraints on all three
classes of words. The key step `Pack.cut` preserves them as the rank
drops by one.
-/

noncomputable section
namespace Shannon.Layer.Active.Return
open Tensor Target Flags Axial
open scoped Classical BigOperators

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]

section
variable {d : ℕ} {a b r : Form E} {K J N : Space E} {X Y : Flag E}

omit [Finite E] in
lemma orth (h : hit a K) (e : ¬ hit b (K ⊓ a.ker)) (g : hit b K) : ¬hit (a + b) K := by
  obtain ⟨x, hx, ex⟩ := hit_iff.mp h
  have all (y : E) (hy : y ∈ K) : b y = a y * b x := by
    have t : b (y + a y • x) = 0 := miss e (Submodule.mem_inf.mpr
      ⟨K.add_mem hy (K.smul_mem _ hx), by simp [LinearMap.mem_ker, ex, double]⟩)
    change b (y + a y • x) = 0 at t
    rw [map_add, map_smul, smul_eq_mul] at t
    exact add_right_cancel (t.trans (double _).symm)
  have t : b x = 1 := by
    apply (show b x = 0 ∨ b x = 1 from (show ∀ v : F, v = 0 ∨ v = 1 by decide) _).resolve_left
    intro q
    exact g fun y hy => show b y = 0 by rw [all y hy, q, mul_zero]
  exact fun f => f fun y hy => show a y + b y = 0 by rw [all y hy, t, mul_one, double]

omit [Finite E] in
lemma exchange (h : hit a K) (e : hit b (K ⊓ a.ker)) : hit a (K ⊓ b.ker) := by
  by_contra no
  have s := orth (e.mono inf_le_left) no h
  obtain ⟨x, hx, ex⟩ := hit_iff.mp e
  have p : b x + a x = 0 := miss s hx.1
  rw [ex, show a x = 0 from hx.2, add_zero] at p
  exact one_ne_zero p

omit [Finite E] in
lemma cut_join (h : hit a (J ⊓ K)) :
    (J ⊔ K) ⊓ a.ker = J ⊓ a.ker ⊔ K ⊓ a.ker := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  obtain ⟨x, hx, ex⟩ := hit_iff.mp h
  intro v hv
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (Submodule.mem_inf.mp hv).1
  have e : a y + a z = 0 := (map_add a y z).symm.trans (Submodule.mem_inf.mp hv).2
  refine Submodule.mem_sup.mpr ⟨y + a y • x, Submodule.mem_inf.mpr ⟨J.add_mem hy
    (J.smul_mem _ hx.1), ?_⟩, z + a y • x, Submodule.mem_inf.mpr ⟨K.add_mem hz
    (K.smul_mem _ hx.2), ?_⟩, ?_⟩
  · simp [LinearMap.mem_ker, ex, double]
  · simp [LinearMap.mem_ker, ex, add_comm (a z), e]
  · rw [add_add_add_comm, double, add_zero]

lemma flat (h : N ≤ K) (dN : Module.finrank F N = d) (dK : Module.finrank F K = d + 1)
    (ha : hit a K) (hn : ¬hit a N) : K ⊓ a.ker = N :=
  (Submodule.eq_of_le_of_finrank_eq (le_inf h (miss hn)) (dN.trans (rank_cut ha dK).symm)).symm

lemma seen (h : N ≤ K) (dN : Module.finrank F N = d) (dK : Module.finrank F K = d + 1)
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
  refine ⟨inf_le_inf_right _ p.sub, exchange p.alive hy, ?_, ?_⟩
  · simp only [Active.cut, p.floor, inf_right_comm]
  · change Y.2 ⊓ a.ker = (X.2 ⊓ a.ker ⊔ K ⊓ a.ker) ⊓ r.ker
    rw [p.top, inf_right_comm, cut_join (ha.mono (le_inf hx p.sub))]

lemma Side.zero (p : Side r K X Y) (u : Dims 0 X) (dk : Module.finrank F K = 1)
    (hr : hit r K) (ha : hit a K) (hx : hit a X.2) (hy : hit a Y.2) : False := by
  have one {D : Space E} (hD : Module.finrank F D = 1) (s : hit r D) (t : hit a D) :
      D ≤ (r + a).ker := by
    apply miss
    refine orth s ?_ t
    rw [flat (N := ⊥) bot_le (finrank_bot _ _) hD s (fun h => h bot_le)]
    exact fun h => h bot_le
  apply hy
  rw [p.top]
  intro v hv
  have q : r v + a v = 0 := sup_le (one u.2.2 p.alive hx) (one dk hr ha) hv.1
  rwa [show r v = 0 from hv.2, zero_add] at q

/-! ## The positive roles of a returning flag -/

variable {χ : Space E → Prop}

def Ride (r a b : Form E) (K : Space E) : Prop :=
  hit a (K ⊓ r.ker) ∧ hit b (K ⊓ a.ker)

omit [Finite E] in
lemma Ride.active (p : Ride r a b K) : hit (a + b) K :=
  gate.active (X := (K, K)) (i := 1) (show Full a b (K, K) from ⟨p.1.mono inf_le_left, p.2⟩)

lemma Ride.seen (p : Ride r a b K) (u : Dims d X) (h : X.1 ≤ K)
    (dk : Module.finrank F K = d + 1) : ¬Core a b X :=
  fun g => (Return.seen h u.2.1 dk (p.1.mono inf_le_left) p.2).elim g.1 g.2.1

omit [Finite E] in
lemma Side.arm (p : Side r K X Y)
    (ha : Ride r a b K) (fx : Arm a b χ X) (fy : Arm a b χ Y) :
    High a b X ∧ High a b Y := by
  have e : K ⊓ r.ker ≤ Y.2 := by rw [p.top]; exact inf_le_inf_right _ le_sup_right
  have h := fy.resolve_right (fun l => l.1 (ha.1.mono e))
  exact ⟨fx.resolve_right (fun l => l.1 (h.1.mono (p.floor ▸ inf_le_left))), h⟩

lemma Side.core (p : Side r K X Y) (u : Dims d X) (dk : Module.finrank F K = d + 1)
    (ha : Ride r a b K) (hx : hit (a + b) X.2) (g : Core a b Y) :
    ¬ hit a X.2 ∧ hit b X.1 ∧ Y.1 = X.2 ⊓ b.ker := by
  have f := seen p.sub u.2.1 dk (ha.1.mono inf_le_left) ha.2
  have flat' {c : Form E} (q : hit c X.2) (hc : ¬hit c Y.1) : X.2 ⊓ c.ker = Y.1 :=
    flat (by rw [p.floor]; exact inf_le_left)
      (by rw [p.floor, rank_cut p.alive u.2.2]) u.2.2 q hc
  have no : ¬hit a X.2 := by
    intro ax
    have ea := flat' ax g.1
    have bx : ¬hit b X.2 := by
      intro bx
      exact hx (miss (orth ax (by rw [ea]; exact g.2.1) bx))
    have hax := f.resolve_right (fun x => bx (x.mono u.1))
    have hroot : hit r X.1 := fun e =>
      g.1 (hax.mono (p.floor.symm ▸ le_inf u.1 e))
    have bz : K ⊓ b.ker = X.1 :=
      flat p.sub u.2.1 dk (ha.2.mono inf_le_left) (fun z => bx (z.mono u.1))
    have x : ¬hit a ((K ⊓ r.ker) ⊓ b.ker) := by
      rw [inf_right_comm, bz]
      exact fun m => g.1 (m.mono (by rw [p.floor]; exact inf_le_inf_right _ u.1))
    have y : hit b (K ⊓ r.ker) := by
      by_contra z
      exact x (by rw [inf_eq_left.mpr (miss z)]; exact ha.1)
    have z := orth y x ha.1
    rw [add_comm] at z
    apply g.2.2
    rw [p.top, cut_join (hroot.mono (le_inf u.1 p.sub)), ← p.floor]
    exact sup_le (miss (add_miss g.1 g.2.1)) (miss z)
  have hb := f.resolve_left (fun x => no (x.mono u.1))
  exact ⟨no, hb, (flat' (hb.mono u.1) g.2.1).symm⟩

end

/-! ## Incidences preserved by a high cut -/

variable {β : Type} {G : Model β} {L : β → Flag E} {s m t : Finset β} {d j n k : ℕ} {g : ℝ}

variable {a r : Form E} {x : β → Prop} {f : β → E}

/-- An ordinary flag has type X or Z. An X has an affine lift.
The lower space of a returning letter stores its whole kernel. -/
inductive Link (L : β → Flag E) (s t : Finset β) (x : β → Prop) (f : β → E)
    (r : Form E) (i j k : β) : Prop
  | xx (sj : j ∈ s) (sk : k ∈ s) (xj : x j) (xk : x k)
    (lower : (L j).1 = (L k).1) (upper : (L k).2 = (L i).1)
    (lift : f j + f k ∈ (L j).2) (diff : f j + f k ∉ (L j).1)
  | xz (sj : j ∈ s) (sk : k ∈ s) (xj : x j) (zk : ¬x k)
    (side : Side r (L i).1 (L j) (L k))
  | tz (tj : j ∈ t) (sk : k ∈ s) (zk : ¬x k)
    (same : (L j).1 = (L i).1) (floor : (L k).1 = (L i).1 ⊓ r.ker)

  | tm (tj : j ∈ t) (sk : k ∉ s) (tk : k ∉ t)
    (same : (L j).1 = (L i).1) (floor : (L k).1 = (L i).1 ⊓ r.ker)

structure Pack (d : ℕ) (G : Model β) (L : β → Flag E) (s m t : Finset β)
    (x : β → Prop) (f : β → E) (r : Form E) : Prop where
  base : Marked d G L s m
  symm : Symm G
  kinds : ∀ ⦃i j k⦄, i ∈ s → j ∈ s → k ∈ s → G.H i j k → x i → x j
  dis : Disjoint (s ∪ m) t
  dim : ∀ ⦃i⦄, i ∈ t → Module.finrank F (L i).1 = d + 1
  live : ∀ ⦃i⦄, i ∈ t → hit r (L i).1
  edge : ∀ ⦃i j k⦄, i ∈ t → j ∈ s ∪ m ∪ t → k ∈ s ∪ m ∪ t → G.H i j k →
    (i = j ∧ j = k) ∨ Link L s t x f r i j k ∨ Link L s t x f r i k j

def Charts (n : ℕ) (G : Model β) (L : β → Flag E) (s : Finset β) (x : β → Prop) :=
  Scope (some n) G L (s.filter x) ∧ Scope (some n) G L (s.filter fun i => ¬x i)

lemma Charts.cut (c : Charts n G L s x) (h : System (d + 1) G L s) (a : Form E) :
    Charts n G (fun i => Active.cut a (L i)) (keep L s (front a)) x := by
  constructor
  · exact c.1.front (h.sub (Finset.filter_subset _ _)) a
      (fun i hi => Finset.mem_filter.mpr ⟨(kept.mp (Finset.mem_filter.mp hi).1).1,
        (Finset.mem_filter.mp hi).2⟩)
      (fun _ hi => (kept.mp (Finset.mem_filter.mp hi).1).2)
  · exact c.2.front (h.sub (Finset.filter_subset _ _)) a
      (fun i hi => Finset.mem_filter.mpr ⟨(kept.mp (Finset.mem_filter.mp hi).1).1,
        (Finset.mem_filter.mp hi).2⟩)
      (fun _ hi => (kept.mp (Finset.mem_filter.mp hi).1).2)

def advance (r a : Form E) (X : Flag E) := hit a (X.1 ⊓ r.ker)

omit [Finite E] in
lemma shift (a : Form E) (L : β → Flag E) (f : β → E) :
    ∃ g : β → E, ∀ i, hit a (L i).1 → g i + f i ∈ (L i).1 ∧ a (g i) = 0 := by
  have h (i : β) : ∃ y : E, hit a (L i).1 → y + f i ∈ (L i).1 ∧ a y = 0 := by
    by_cases e : hit a (L i).1
    · obtain ⟨v, hv, p⟩ := hit_iff.mp e
      refine ⟨a (f i) • v + f i, fun _ => ⟨?_, ?_⟩⟩
      · rw [add_assoc, double, add_zero]; exact Submodule.smul_mem _ _ hv
      · simp [p, double]
    · exact ⟨0, fun p => (e p).elim⟩
  exact Classical.axiomOfChoice h

omit [Finite E] in
lemma Link.cut {i j k : β} (h : Link L s t x f r i j k) (p : ∀ i ∈ s, (L i).1 ≤ (L i).2)
    (hj : hit a (L j).1) (hk : hit a (L k).1)
    (hj' : j ∈ t → advance r a (L j)) {g : β → E}
    (q : ∀ i, hit a (L i).1 → g i + f i ∈ (L i).1 ∧ a (g i) = 0) :
    Link (fun i => Active.cut a (L i)) (keep L s (front a))
      (keep L t (advance r a)) x g r i j k := by
  cases h with
  | xx sj sk xj xk lo up l y =>
    have h' := (q k hk).1
    rw [← lo] at h'
    have z : (g j + g k) + (f j + f k) ∈ (L j).1 := by
      rw [add_add_add_comm]; exact Submodule.add_mem _ (q j hj).1 h'
    refine .xx (kept.mpr ⟨sj, hj⟩) (kept.mpr ⟨sk, hk⟩) xj xk (congrArg (· ⊓ a.ker) lo)
      (congrArg (· ⊓ a.ker) up) (Submodule.mem_inf.mpr ⟨?_, ?_⟩) ?_
    · simpa only [add_assoc (g j + g k), double, add_zero] using Submodule.add_mem _ (p j sj z) l
    · simp [LinearMap.mem_ker, (q j hj).2, (q k hk).2]
    · intro bad
      apply y
      simpa only [← add_assoc, double, zero_add] using
        Submodule.add_mem _ (show g j + g k ∈ (L j).1 from bad.1) z
  | xz sj sk xj zk u =>
    exact .xz (kept.mpr ⟨sj, hj⟩) (kept.mpr ⟨sk, hk⟩) xj zk (u.cut (p j sj) hj hk)
  | tz tj sk zk u l =>
    exact .tz (kept.mpr ⟨tj, hj' tj⟩) (kept.mpr ⟨sk, hk⟩) zk (congrArg (· ⊓ a.ker) u)
      (by simp only [Active.cut, l, inf_right_comm])

  | tm tj sk tk u l =>
    exact .tm (kept.mpr ⟨tj, hj' tj⟩) (fun y => sk (kept.mp y).1)
      (fun y => tk (kept.mp y).1) (congrArg (· ⊓ a.ker) u)
      (by simp only [Active.cut, l, inf_right_comm])

lemma Pack.cut (h : Pack (d + 1) G L s m t x f r) (a : Form E) :
    ∃ g : β → E, Pack d G (fun i => Active.cut a (L i)) (keep L s (front a))
      (keep L m (front a)) (keep L t (advance r a)) x g r := by
  obtain ⟨g, hg⟩ := shift a L f
  have sub := Finset.union_subset_union (subset L s (front a)) (subset L m (front a))
  refine ⟨g, h.base.cut a, h.symm, fun _ _ _ hi hj hk =>
    h.kinds (kept.mp hi).1 (kept.mp hj).1 (kept.mp hk).1,
    h.dis.mono sub (subset _ _ _), ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hi, q⟩ := kept.mp hi
    exact rank_cut ((show hit a ((L i).1 ⊓ r.ker) from q).mono inf_le_left) (h.dim hi)
  · exact fun _ hi => exchange (h.live (kept.mp hi).1) (kept.mp hi).2
  have mem {i : β} (hi : i ∈ keep L s (front a) ∪ keep L m (front a) ∪ keep L t (advance r a)) :
      i ∈ s ∪ m ∪ t ∧ hit a (L i).1 ∧ (i ∈ t → advance r a (L i)) := by
    refine ⟨Finset.union_subset_union sub (subset _ _ _) hi, ?_⟩
    rcases Finset.mem_union.mp hi with p | p
    · exact ⟨(Finset.mem_union.mp p).elim (fun y => (kept.mp y).2) (fun y => (kept.mp y).2),
        fun y => (Finset.disjoint_left.mp h.dis (sub p) y).elim⟩
    · exact ⟨(show hit a ((L i).1 ⊓ r.ker) from (kept.mp p).2).mono inf_le_left,
        fun _ => (kept.mp p).2⟩
  intro i j k hi hj hk e
  obtain ⟨hj, aj, bj⟩ := mem hj
  obtain ⟨hk, ak, bk⟩ := mem hk
  have z (i) (hi : i ∈ s) := (h.base.flags.dims hi).1
  exact (h.edge (kept.mp hi).1 hj hk e).imp_right fun p =>
    p.imp (fun y => y.cut z aj ak bj hg) (fun y => y.cut z ak aj bk hg)

end Shannon.Layer.Active.Return

module

public import Shannon.UpperLayers

@[expose] public section

/-!
# Outside coordinates of a projected flag

Keep the original upper space U and the kernel K of the rows used so
far. A coordinate outside U is available if its axis lies in K + U.
A row hitting the projected upper leaves this set unchanged. Adjacent
flags with distinct projected uppers determine the same sum K + U.
A cut meeting each lower preserves this distinction.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags
open scoped Classical BigOperators

variable {E β : Type} [AddCommGroup E] [Module F E] {G : Model β}
  {L : β → Flag E} {s t : Finset β} {K : Space E} {a : Form E} {n d : ℕ}

structure Chart (E β : Type) [AddCommGroup E] [Module F E] where
  I : Type
  axes : Finset I
  e : I → E
  p : I → Form E
  U : β → Space E
  tip : β → I
  dual : ∀ i ∈ axes, ∀ j ∈ axes, p i (e j) = if i = j then 1 else 0
  zero : ∀ i, ∀ j ∈ axes, e j ∉ U i → U i ≤ (p j).ker

namespace Chart
variable {C : Chart E β}

def outside (C : Chart E β) (K : Space E) (i : β) : Finset C.I :=
  C.axes.filter (fun j => C.e j ∉ C.U i ∧ C.e j ∈ K ⊔ C.U i)

/-- In a cyclic triple, the next upper adds its own exceptional axis.
The third upper also contains that axis. -/
def Step (C : Chart E β) (i j k : β) : Prop :=
  C.U j ≤ adjoin (C.U i) (C.e (C.tip j)) ∧ C.e (C.tip j) ∈ C.U k

def Cycle (C : Chart E β) (i j k : β) : Prop :=
  C.Step i j k ∧ C.Step j k i ∧ C.Step k i j

structure Fits (C : Chart E β) (G : Model β) (L : β → Flag E) (s : Finset β)
    (K : Space E) : Prop where
  upper : ∀ ⦃i⦄, i ∈ s → (L i).2 = K ⊓ C.U i
  size : ∀ ⦃i j⦄, i ∈ s → j ∈ s →
    (C.axes.filter fun h => C.e h ∈ C.U i).card = (C.axes.filter fun h => C.e h ∈ C.U j).card
  tip : ∀ ⦃i⦄, i ∈ s → C.tip i ∈ C.axes ∧ C.e (C.tip i) ∈ C.U i ∧
    (L i).2 ⊓ (C.p (C.tip i)).ker ≤ (L i).1
  cycle : ∀ ⦃i j k⦄, i ∈ s → j ∈ s → k ∈ s → G.H i j k → i ≠ j →
    C.Cycle i j k ∨ C.Cycle i k j

lemma Fits.next (h : C.Fits G L s K) {i j k : β} (hi : i ∈ s) (hj : j ∈ s)
    (hk : k ∈ s) (e : G.H i j k) (ne : i ≠ j) : ∃ b ∈ C.axes, C.U j ≤ adjoin (C.U i) (C.e b) := by
  rcases h.cycle hi hj hk e ne with a | a
  · exact ⟨_, (h.tip hj).1, a.1.1⟩
  · exact ⟨_, (h.tip hk).1, a.2.1.1.trans (adjoin_le a.1.1 (Submodule.mem_sup_left a.2.1.2))⟩

def Count (C : Chart E β) (s : Finset β) (K : Space E) (n : ℕ) : Prop :=
  ∀ ⦃i⦄, i ∈ s → (C.outside K i).card = n

lemma Fits.sub (h : C.Fits G L s K) (ht : t ⊆ s) : C.Fits G L t K :=
  ⟨fun _ hi => h.upper (ht hi), fun _ _ hi hj => h.size (ht hi) (ht hj),
    fun _ hi => h.tip (ht hi), fun _ _ _ hi hj hk => h.cycle (ht hi) (ht hj) (ht hk)⟩

lemma Count.sub (h : C.Count s K n) (ht : t ⊆ s) : C.Count t K n :=
  fun _ hi => h (ht hi)

lemma Fits.cut (h : C.Fits G L s K) (a : Form E) :
    C.Fits G (fun i => Active.cut a (L i)) s (K ⊓ a.ker) := by
  refine ⟨?_, h.size, fun i hi => ⟨(h.tip hi).1, (h.tip hi).2.1,
    fun v hv => ⟨(h.tip hi).2.2 ⟨hv.1.1, hv.2⟩, hv.1.2⟩⟩, h.cycle⟩
  intro i hi
  change (L i).2 ⊓ a.ker = _
  rw [h.upper hi, inf_right_comm]

lemma Fits.miss (h : C.Fits G L s K) (ha : ∀ ⦃i⦄, i ∈ s → ¬hit a (L i).2) :
    C.Fits G L s (K ⊓ a.ker) := by
  refine ⟨?_, h.size, h.tip, h.cycle⟩
  intro i hi
  rw [inf_right_comm, ← h.upper hi, inf_eq_left.mpr (Active.miss (ha hi))]

lemma Fits.hit_eq (h : C.Fits G L s K) {i} (hi : i ∈ s) (ha : hit a (L i).2) :
    C.outside (K ⊓ a.ker) i = C.outside K i := by
  rw [h.upper hi] at ha
  obtain ⟨x, hx, ex⟩ := hit_iff.mp ha
  have eq : K ⊓ a.ker ⊔ C.U i = K ⊔ C.U i := by
    refine le_antisymm (sup_le_sup_right inf_le_left _) (sup_le ?_ le_sup_right)
    intro v hv
    refine Submodule.mem_sup.mpr ⟨v + a v • x, Submodule.mem_inf.mpr
      ⟨K.add_mem hv (K.smul_mem _ hx.1), ?_⟩, a v • x, (C.U i).smul_mem _ hx.2, ?_⟩
    · simp only [LinearMap.mem_ker, map_add, map_smul, smul_eq_mul, ex, mul_one, double]
    · rw [add_assoc, double, add_zero]
  simp only [outside, eq]

lemma outside_sub (C : Chart E β) (K : Space E) (a : Form E) (i : β) :
    C.outside (K ⊓ a.ker) i ⊆ C.outside K i := by
  intro j hj
  obtain ⟨p, q, r⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨p,
    q, (show K ⊓ a.ker ⊔ C.U i ≤ K ⊔ C.U i from sup_le_sup_right inf_le_left _) r⟩

variable [Finite E]

lemma proper (f : System 0 G L s) {i j k : β} (hi : i ∈ s) (hj : j ∈ s)
    (hk : k ∈ s) (e : G.H i j k) : (i = j ∧ j = k) ∨ ¬ (L j).2 ≤ (L i).2 := by
  obtain ⟨y, hy, ny⟩ := (f.dims hj).one
  obtain ⟨z, hz, nz⟩ := (f.dims hk).one
  rcases f.edges hi hj hk e with h | g | g
  · exact .inl h
  · refine .inr fun le => nz ?_
    simpa only [double, zero_add] using
      g.points (f.dims hi) (f.dims hj) (le hy) hy hz ny ny nz
  · refine .inr fun le => nz ?_
    simpa only [add_right_comm y z y, double, zero_add] using
      g.points (f.dims hi) (f.dims hk) (le hy) hz hy ny nz ny

/-- On a proper edge, neither projected upper lies in the other. -/
def Distinct (G : Model β) (L : β → Flag E) (s : Finset β) : Prop :=
  ∀ ⦃i j k⦄, i ∈ s → j ∈ s → k ∈ s → G.H i j k → i ≠ j → ¬ (L j).2 ≤ (L i).2

lemma distinct (f : System 0 G L s) : Distinct G L s :=
  fun _ _ _ hi hj hk e ne => (proper f hi hj hk e).resolve_left fun p => ne p.1

omit [Finite E] in
lemma Distinct.sub (h : Distinct G L s) (ht : t ⊆ s) : Distinct G L t :=
  fun _ _ _ hi hj hk => h (ht hi) (ht hj) (ht hk)

lemma Distinct.front (h : Distinct G L s) (f : System d G L s)
    (a : Form E) (ht : t ⊆ s) (ha : ∀ ⦃i⦄, i ∈ t → hit a (L i).1) :
    Distinct G (fun i => cut a (L i)) t := by
  intro i j k hi hj hk e ne le
  have m : hit a ((L j).2 ⊓ (L i).2 : Space E) := by
    rcases f.edges (ht hi) (ht hj) (ht hk) e with ⟨rfl, _⟩|v|v
    · contradiction
    · exact (ha hj).mono (le_inf (f.dims (ht hj)).1 v.next)
    exact (ha hi).mono (le_inf v.rotate.rotate.next (f.dims (ht hi)).1)
  obtain ⟨x, hx, ex⟩ := hit_iff.mp m
  apply h (ht hi) (ht hj) (ht hk) e ne
  intro v hv
  have t : v + a v • x ∈ (cut a (L j)).2 := by
    refine Submodule.mem_inf.mpr ⟨(L j).2.add_mem hv ((L j).2.smul_mem _ hx.1), ?_⟩
    simp [ex, double]
  have y := (L i).2.add_mem (show v + a v • x ∈ (L i).2 from (le t).1)
    ((L i).2.smul_mem (a v) hx.2)
  rwa [add_assoc, double, add_zero] at y

omit [Finite E] in
lemma Fits.added (h : C.Fits G L s K) {i j : β} {b : C.I} (hi : i ∈ s) (hj : j ∈ s)
    (ns : ¬(L j).2 ≤ (L i).2) (hb : b ∈ C.axes) (r : C.U j ≤ adjoin (C.U i) (C.e b)) :
    b ∈ C.outside K i := by
  rw [h.upper hi, h.upper hj] at ns
  obtain ⟨v, hv, nv⟩ := Set.not_subset.mp (show ¬ (↑(K ⊓ C.U j) : Set E) ⊆ ↑(K ⊓ C.U i) from ns)
  have nu : v ∉ C.U i := fun p => nv (Submodule.mem_inf.mpr ⟨hv.1, p⟩)
  rcases cases_mem (r hv.2) with p|⟨t, ht, eq⟩
  · contradiction
  refine Finset.mem_filter.mpr ⟨hb, fun p => nu (eq ▸ (C.U i).add_mem ht p), ?_⟩
  exact Submodule.mem_sup.mpr ⟨v, hv.1, t, ht, by rw [eq, add_comm t, add_assoc, double, add_zero]⟩

omit [Finite E] in
lemma Fits.extend (h : C.Fits G L s K) (f : Distinct G L s)
    {i j k : β} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (e : G.H i j k) (ne : i ≠ j) :
    ∃ b ∈ C.outside K i, C.U j ≤ adjoin (C.U i) (C.e b) := by
  obtain ⟨b, hb, r⟩ := h.next hi hj hk e ne
  exact ⟨b, h.added hi hj (f hi hj hk e ne) hb r, r⟩

omit [Finite E] in
lemma Fits.shared (h : C.Fits G L s K) (f : Distinct G L s) (g : Symm G)
    {i j k : β} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (e : G.H i j k) :
    K ⊔ C.U i = K ⊔ C.U j := by
  by_cases ne : i = j
  · rw [ne]
  have part {i j k} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (e : G.H i j k) (ne : i ≠ j) :
      K ⊔ C.U j ≤ K ⊔ C.U i := by
    obtain ⟨b, hb, r⟩ := h.extend f hi hj hk e ne
    exact sup_le le_sup_left (r.trans (adjoin_le le_sup_right (Finset.mem_filter.mp hb).2.2))
  exact le_antisymm (part hj hi hk (g.swap e) (Ne.symm ne)) (part hi hj hk e ne)

omit [Finite E] in
lemma Fits.equal_count (h : C.Fits G L s K) (f : Distinct G L s) (g : Symm G)
    {i j k : β} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (e : G.H i j k) :
    (C.outside K i).card = (C.outside K j).card := by
  have eq := h.shared f g hi hj hk e
  have split (i : β) : (C.axes.filter fun b => C.e b ∈ C.U i).card +
      (C.outside K i).card = (C.axes.filter fun b => C.e b ∈ K ⊔ C.U i).card := by
    let t := C.axes.filter fun b => C.e b ∈ K ⊔ C.U i
    have a : t.filter (fun b => C.e b ∈ C.U i) = C.axes.filter fun b => C.e b ∈ C.U i := by
      ext b; simp only [t, Finset.mem_filter]
      exact ⟨fun w => ⟨w.1.1, w.2⟩, fun w => ⟨⟨w.1, Submodule.mem_sup_right w.2⟩, w.2⟩⟩
    have b : t.filter (fun b => C.e b ∉ C.U i) = C.outside K i := by
      ext b; simp only [t, outside, Finset.mem_filter]; tauto
    rw [← a, ← b, Finset.card_filter_add_card_filter_not]
  have x := split i
  rw [h.size hi hj, eq, ← split j] at x
  exact Nat.add_left_cancel x

lemma Fits.extension (h : C.Fits G L s K) (f : System 0 G L s)
    {i j k : β} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (e : G.H i j k) (ne : i ≠ j) :
    ∃ b ∈ C.outside K i, C.U j ≤ adjoin (C.U i) (C.e b) :=
  h.extend (distinct f) hi hj hk e ne

lemma Fits.same (h : C.Fits G L s K) (f : System 0 G L s) (g : Symm G)
    {i j k : β} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (e : G.H i j k) :
    (C.outside K i).card = (C.outside K j).card :=
  h.equal_count (distinct f) g hi hj hk e

lemma Fits.stationary (h : C.Fits G L s K) (f : System 0 G L s)
    {i j k : β} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (e : G.H i j k)
    (ha : ¬hit a (L i).2) (eq : (C.outside (K ⊓ a.ker) i).card = (C.outside K i).card) :
    ¬hit a (L j).2 := by
  by_cases ne : i = j
  · rwa [← ne]
  obtain ⟨b, hb, r⟩ := h.extension f hi hj hk e ne
  rw [← Finset.eq_of_subset_of_card_le (C.outside_sub K a i) eq.ge] at hb
  have u : C.U j ≤ K ⊓ a.ker ⊔ C.U i :=
    r.trans (adjoin_le le_sup_right (Finset.mem_filter.mp hb).2.2)
  rw [h.upper hi] at ha
  rw [h.upper hj]
  intro p
  apply p
  intro v hv
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp (u hv.2)
  have hy' : y ∈ K := by
    simpa only [← add_assoc, double, zero_add] using K.add_mem hx.1 hv.1
  exact a.ker.add_mem hx.2 (Active.miss ha (Submodule.mem_inf.mpr ⟨hy', hy⟩))

end Chart
end Shannon.Layer.Active

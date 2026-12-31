module

public import Shannon.Crown

@[expose] public section

/-!
# Resolving the classes in increasing order of size

A pending class still offers all its leaves. For a resolved class
the table R records the selected centers. When processing D we can
charge every star of level D and remove it by ordered transfer.
-/

noncomputable section
namespace Shannon.Layer.Crown
open Tensor Target Active.Selection
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Classes (ι : Type) := Finset (Finset ι)
abbrev Table (ι : Type) := Finset ι → Finset (Word ι)

def centers (a : Fin 3) (P : Classes ι) :=
  Finset.univ.filter (fun c : Word ι => res c = a ∧ level c ∈ P)

def kept (R : Table ι) (c : Word ι) := (masks c).filter fun D => c ∈ R D
def pending (P : Classes ι) (c : Word ι) := masks c ∩ P

def pool (a : Fin 3) (P : Classes ι) (R : Table ι) :=
  Finset.univ.filter (fun x : Point ι => x.1 ∈ centers a P ∧
    (x.2 = level x.1 ∨ (x.2 ∈ masks x.1 ∧ (x.2 ∈ P ∨ x.1 ∈ R x.2))))

def star (R : Table ι) (c : Word ι) :=
  (insert (level c) (kept R c)).image (fun D => (c,D))

structure Ready (P : Classes ι) (R : Table ι) : Prop where
  free : ∀ D, Free (words ι) (R D)
  fresh : ∀ D ∈ P, R D = ∅

variable {a : Fin 3} {c : Word ι} {P : Classes ι} {R : Table ι} {D : Finset ι}
    {x y z : Point ι}

@[simp] lemma center_mem : c ∈ centers a P ↔ res c = a ∧ level c ∈ P := by simp [centers]

@[simp] lemma star_mem : x ∈ star R c ↔ x.1 = c ∧ (x.2 = level c ∨ x.2 ∈ kept R c) := by
  obtain ⟨x,d⟩ := x
  simp [star,Prod.mk.injEq,eq_comm,and_left_comm,and_comm,or_and_right]

lemma pool_mem : x ∈ pool a P R ↔ (res x.1 = a ∧ level x.1 ∈ P) ∧
    (x.2 = level x.1 ∨ (x.2 ∈ masks x.1 ∧ (x.2 ∈ P ∨ x.1 ∈ R x.2))) := by
  simp [pool]

lemma valid (h : x ∈ pool a P R) : Valid x :=
  (pool_mem.mp h).2.imp_right And.left

def Least (P : Classes ι) (D : Finset ι) := ∀ E ∈ P, D.card ≤ E.card

lemma past (p : Least P D) (h : D = level c) (e : x.2 ∈ masks c) : x.2 ∉ P :=
  fun f => (Finset.card_lt_card (small e)).not_ge (h ▸ p _ f)

lemma cross (h : Ready P R) (p : Least P D)
    (hx : x ∈ pool a P R) (hy : y ∈ pool a P R) (hz : z ∈ pool a P R)
    (e : (board ι).H x y z) (dx : level x.1 = D) :
    (x.1 = y.1 ∧ y.1 = z.1) ∨ (Leaf y D ∧ Leaf z D) := by
  have hx' := pool_mem.mp hx
  have hy' := pool_mem.mp hy
  have hz' := pool_mem.mp hz
  rcases classify (valid hx) (valid hy) (valid hz) e (hx'.1.1.trans hy'.1.1.symm)
    (hy'.1.1.trans hz'.1.1.symm) with g|⟨E,H⟩
  · exact .inl g
  have old (q : Leaf x E) : E ∉ P :=
    fun t => (Finset.card_lt_card (small q.2)).not_ge (dx.symm ▸ p _ t)
  have sel {v : Point ι} (hv : v ∈ pool a P R) (q : Leaf v E) (r : E ∉ P) : v.1 ∈ R E := by
    have m := (pool_mem.mp hv).2
    rw [q.1] at m
    exact (m.resolve_left ((Finset.ssubset_iff_subset_ne.mp (small q.2)).2)).2.resolve_left r
  rcases H with ⟨u,v,w⟩|⟨g,v,w⟩|⟨g,w,u⟩|⟨g,u,v⟩
  · exact .inl (h.free E (sel hx u (old u)) (sel hy v (old u)) (sel hz w (old u)) (center_line e))
  · rw [← dx,g]; exact .inr ⟨v,w⟩
  · exact (old u (g ▸ hy'.1.2)).elim
  · exact (old u (g ▸ hz'.1.2)).elim

def upper (a : Fin 3) (P : Classes ι) (R : Table ι) (D : Finset ι) :=
  (pool a P R).filter fun x => level x.1 = D

lemma upper_cost {V : Global cap} {w : Point ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : Ready P R) (p : Least P D) (d : D ∈ P)
    (v : Word ι → ℝ) (hv : ∀ c, 0 ≤ v c)
    (bound : ∀ c, v c ≤ cost V (board ι) w (star R c)) :
    (∑ c ∈ centers a {D}, v c) ≤ cost V (board ι) w (upper a P R D) := by
  let C := centers a {D}
  have info {c} (g : c ∈ C) : res c = a ∧ level c = D := by simpa [C] using g
  have mem {c} (g : c ∈ C) {x} (f : x ∈ star R c) : x ∈ upper a P R D := by
    obtain ⟨s,t⟩ := star_mem.mp f
    apply Finset.mem_filter.mpr
    rw [pool_mem,s]
    refine ⟨⟨⟨(info g).1,by rwa [(info g).2]⟩,t.imp_right ?_⟩,(info g).2⟩
    exact fun e => ⟨(Finset.mem_filter.mp e).1,.inr (Finset.mem_filter.mp e).2⟩
  rw [← Finset.sum_coe_sort C v,← independent_price V (fun i : C => v i.val) (fun i => hv i.val)]
  refine quotient V _ w _ _ (fun i : C => star R i) _ hw (fun i _ => mem i.property) ?_
    (fun _ => bound _)
  intro i j k x y z hx hy hz e
  have a' := Finset.mem_filter.mp (mem i.property hx)
  have b' := Finset.mem_filter.mp (mem j.property hy)
  have c' := Finset.mem_filter.mp (mem k.property hz)
  rcases cross h p a'.1 b'.1 c'.1 e a'.2 with ⟨u,v⟩|⟨u,v⟩
  · rw [(star_mem.mp hx).1,(star_mem.mp hy).1] at u
    rw [(star_mem.mp hy).1,(star_mem.mp hz).1] at v
    exact ⟨Subtype.ext u,Subtype.ext v⟩
  · exact ((Finset.ssubset_iff_subset_ne.mp (small u.2)).2 b'.2.symm).elim

lemma move {V : Global cap} {U : Finset (Word ι)} (t : Axial.Contact (T := cap) V)
    {w : Point ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : Ready P R) (p : Least P D) (d : D ∈ P) :
    let Y := pool a (P.erase D) (Function.update R D U)
    let Z := pool a (P.erase D) R
    (1-t.p) / t.y * cost V (board ι) w (upper a P R D) +
      t.p * cost V (board ι) w Y + (1-t.p) * cost V (board ι) w Z ≤
      cost V (board ι) w (pool a P R) := by
  intro Y Z
  have ysub : Y ⊆ pool a P R := by
    intro x hx
    obtain ⟨⟨b,l⟩,m⟩ := pool_mem.mp hx
    refine pool_mem.mpr ⟨⟨b,Finset.mem_of_mem_erase l⟩,m.imp_right ?_⟩
    rintro ⟨s,u|u⟩
    · exact ⟨s,.inl (Finset.mem_of_mem_erase u)⟩
    · by_cases e : x.2 = D
      · exact ⟨s,.inl (e.symm ▸ d)⟩
      · rw [Function.update_of_ne e] at u; exact ⟨s,.inr u⟩
  have zsub : Z ⊆ Y := by
    intro x hx
    obtain ⟨l,m⟩ := pool_mem.mp hx
    refine pool_mem.mpr ⟨l,m.imp_right ?_⟩
    rintro ⟨s,u|u⟩
    · exact ⟨s,.inl u⟩
    · by_cases e : x.2 = D
      · rw [e,h.fresh _ d] at u; simp at u
      · exact ⟨s,.inr (by rwa [Function.update_of_ne e])⟩
  refine transfer t hw (Finset.filter_subset _ _) ysub zsub symm ?_ ?_
  · intro i j k hi hj hk e
    obtain ⟨hi,di⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,dj⟩ := Finset.mem_filter.mp hj
    rcases cross h p hi hj (ysub hk) e di with ⟨b,c⟩|⟨b,c⟩
    · exact (Finset.mem_erase.mp (pool_mem.mp hk).1.2).1 (c ▸ dj)
    · exact (Finset.ssubset_iff_subset_ne.mp (small b.2)).2 dj.symm
  · intro i j k hi hj hk e
    obtain ⟨hi,di⟩ := Finset.mem_filter.mp hi
    rcases cross h p hi (ysub hj) (ysub (zsub hk)) e di with ⟨b,c⟩|⟨b,c⟩
    · exact (Finset.mem_erase.mp (pool_mem.mp hj).1.2).1 (b ▸ di)
    · have m := (pool_mem.mp hk).2
      rw [c.1,h.fresh _ d] at m
      simp [(Finset.ssubset_iff_subset_ne.mp (small c.2)).2] at m

end Shannon.Layer.Crown

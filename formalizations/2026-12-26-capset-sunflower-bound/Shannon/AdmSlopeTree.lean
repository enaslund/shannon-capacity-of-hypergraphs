module

public import Shannon.AdmCompatibility
public import Shannon.AdmOffer

@[expose] public section

/-!
# Quotients that preserve the first coefficient

Multiply the four-letter graph by a signed contact. A path through
sums and first slots of forms with first coefficient one carries the
full leaf price to the top. The root can therefore collect all three
first-letter contributions with its attaining form. We compute only
the remaining three coefficients numerically.
-/

namespace Shannon.Adm.Partition
open Tensor Region Linear

structure SlopeBank (τ : Type) where
  signed : ℕ → Tr τ
  slopes : ℕ → Tr τ

/-- Slot zero is the attaining support. Positive even slots carry signed
supports and odd slots carry restrictions of four-letter slopes. -/
def SlopeBank.attach {τ : Type} (B : SlopeBank τ) (u : τ) (p : Tr τ) : Bank τ :=
  ⟨fun i => if i = 0 then p else if i%2 = 1 then
    let q := B.slopes (i/2)
    ⟨u,q.b,q.c⟩
  else B.signed (i/2-1),fun i =>
    let q := B.slopes i
    ⟨u,q.a,q.b,q.c⟩⟩

def SlopeBank.Valid (V : Global adm) (y : ℕ → ℝ) (B : SlopeBank Term) :=
  (∀ i, Supports V y (B.signed i)) ∧ ∀ i, Edge V y (B.slopes i)

variable {V : Global adm} {y : ℕ → ℝ} {B : SlopeBank Term} {p : Tr Term}
  {D : SlopeBank ℝ} {r : Tr ℝ}

lemma SlopeBank.Valid.attach (h : Valid V y B) (hp : Tracks y p r) (l : Lower V r) :
    ∃ D : SlopeBank ℝ, Correct V y (B.attach one p) (D.attach 1 r) := by
  obtain ⟨s,q⟩ := h
  unfold Supports at s
  unfold Edge at q
  choose a ha using s
  choose b hb using q
  refine ⟨⟨a,b⟩,fun j => ?_,fun j => ?_⟩
  · simp only [SlopeBank.attach]
    split
    · exact ⟨hp,l⟩
    split
    · have e := hb (j/2)
      exact ⟨⟨one_ok,e.1.2.1,e.1.2.2⟩,e.2.minor.face⟩
    · exact ha _
  · exact ⟨⟨one_ok,(hb j).1.1,(hb j).1.2.1,(hb j).1.2.2⟩,(hb j).2.minor⟩

/-- Leaves are tagged by 4i+j. A final digit 3 selects a whole signed
fiber and labels from 16 upwards give the empty subset. -/
def tags (i : ℕ) : List (Corner × Sign) :=
  if i < 16 then (choices (letter i)).map (fun j => (Fin.ofNat 4 (i/4),j)) else []

def Tree.carries (k : ℕ) : Tree → Bool
  | .leaf j => j == k
  | .pair false _ a b => a.carries k || b.carries k
  | .pair true .. => false
  | .tri j a _ _ => j%2 == 1 && a.carries k
  | .quad _ a _ _ _ => a.carries k

def fullRoot : Tree → Bool
  | .tri 0 a b c => a.carries 0 && b.carries 1 && c.carries 2
  | _ => false

def slopeCheck (t : Tree) :=
  (fullRoot t || t.carries 3) && t.quick tags (together evenRel (Ak 2))

def tagged (x : Tr Term) (i : ℕ) : Linear :=
  if i < 16 then basic.vec (Fin.ofNat 4 (i/4)) * scalar (incl one (vec x) (letter i)) else 0

def tail3 {τ : Type} (p : Four τ) : Tr τ := ⟨p.b,p.c,p.d⟩

def slopeGate (B : SlopeBank Term) (x p : Tr Term) (t : Tree) : Tr Term :=
  tail3 (t.run (B.attach one p).prices (tagged x)).l

noncomputable section

private def weight (x : Tr ℝ) (a : Four ℝ) (i : ℕ) : ℝ :=
  if i < 16 then a.vec (Fin.ofNat 4 (i/4)) * incl 1 (vec x) (letter i) else 0

variable {C : Bank Term} {E : Bank ℝ} {w : ℕ → ℝ}

private lemma positive (h : Correct V y C E) (hw : ∀ i, 0 ≤ w i) (t : Tree) :
    0 ≤ t.run E.real w := by
  have hp := h.honest
  induction t with
  | leaf i => exact hw i
  | pair s i a b ha hb =>
    cases s
    · exact (hp.plus _ _ ha hb).1
    · exact (hp.sun i _ _ ha hb).1
  | tri i a b c ha hb hc => exact (hp.tri i _ _ _ ha hb hc).1
  | quad i a b c d ha hb hc hd => exact (hp.quad i _ _ _ _ ha hb hc hd).1

private lemma add_run {u f : ℕ → ℝ} (E : Bank ℝ) (e : ∀ i, w i = u i + f i) (t : Tree) :
    t.run E.real w = t.run E.real u + t.run E.real f := by
  induction t with
  | leaf i => exact e i
  | pair s i a b ha hb => cases s <;> simp [Tree.run,ha,hb] <;> simp only [Bank.real] <;> ring
  | tri i a b c ha hb hc => simp only [Tree.run,ha,hb,hc]; simp only [Bank.real]; ring
  | quad i a b c d ha hb hc hd => simp only [Tree.run,ha,hb,hc,hd]; simp only [Bank.real,dot4]; ring

private lemma carried (h : Correct V y C (D.attach 1 r)) (hw : ∀ i, 0 ≤ w i)
    {k : ℕ} {t : Tree} (e : t.carries k = true) :
    w k ≤ t.run (D.attach 1 r).real w := by
  induction t with
  | leaf i => simp only [Tree.carries,beq_iff_eq] at e; subst i; exact le_rfl
  | pair s i a b ha hb =>
    cases s
    · simp only [Tree.carries,Bool.or_eq_true] at e
      rcases e with e|e
      · exact (ha e).trans (le_add_of_nonneg_right (positive h hw b))
      · exact (hb e).trans (le_add_of_nonneg_left (positive h hw a))
    · simp [Tree.carries] at e
  | tri i a b c ha hb hc =>
    simp only [Tree.carries,Bool.and_eq_true,beq_iff_eq] at e
    have hi : i ≠ 0 := by omega
    obtain ⟨_,u,v⟩ := nn₃ (h.1 i).1
    have h₁ : ((D.attach 1 r).signed i).a = 1 := by simp [SlopeBank.attach,hi,e.1]
    simp only [Tree.run,Bank.real,h₁,one_mul]
    exact (ha e.2).trans ((le_add_of_nonneg_right (mul_nonneg u (positive h hw b))).trans
      (le_add_of_nonneg_right (mul_nonneg v (positive h hw c))))
  | quad i a b c d ha hb hc hd =>
    obtain ⟨_,u,v,s⟩ := (h.2 i).1.nn
    have h₁ : ((D.attach 1 r).even i).a = 1 := rfl
    simp only [Tree.run,Bank.real,dot4,h₁,one_mul]
    exact (ha e).trans (((le_add_of_nonneg_right (mul_nonneg u (positive h hw b))).trans
      (le_add_of_nonneg_right (mul_nonneg v (positive h hw c)))).trans
      (le_add_of_nonneg_right (mul_nonneg s (positive h hw d))))

private lemma first_full (h : Correct V y C (D.attach 1 r)) {x : Tr ℝ}
    (hx : Touch V x r) {t : Tree} (e : (fullRoot t || t.carries 3) = true)
    {z : ℝ} (hz : 0 ≤ z) :
    z ≤ t.run (D.attach 1 r).real (weight x ⟨z,0,0,0⟩) := by
  let v := weight x ⟨z,0,0,0⟩
  have hw (i : ℕ) : 0 ≤ v i := by
    unfold v weight
    split
    · exact mul_nonneg (N4.vec (x := ⟨z,0,0,0⟩) ⟨hz,le_rfl,le_rfl,le_rfl⟩ _)
        (choice_cover hx.1 _).nonneg
    · exact le_rfl
  rcases Bool.or_eq_true_iff.mp e with e|e
  · obtain ⟨a,b,c,rfl,ea,eb,ec⟩ : ∃ a b c, t = .tri 0 a b c ∧ a.carries 0 = true ∧
        b.carries 1 = true ∧ c.carries 2 = true := by
      cases t with
      | tri i a b c =>
        cases i
        · simp [fullRoot] at e
          exact ⟨a,b,c,rfl,e.1.1,e.1.2,e.2⟩
        · simp [fullRoot] at e
      | _ => simp [fullRoot] at e
    obtain ⟨hr,hs,hu⟩ := nn₃ (h.1 0).1
    refine le_trans ?_ (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (carried h hw ea) hr)
      (mul_le_mul_of_nonneg_left (carried h hw eb) hs))
      (mul_le_mul_of_nonneg_left (carried h hw ec) hu))
    change z ≤ r.a*(z*x.a) + r.b*(z*x.b) + r.c*(z*x.c)
    linarith only [congrArg (fun s => z*s) hx.2.2]
  · have u : v 3 = z*1 := rfl
    exact (show z ≤ v 3 by rw [u,mul_one]).trans (carried h hw e)

private lemma priced (h : Correct V y C E) {x : Tr ℝ} (hx : unit V (vec x))
    {t : Tree} (hc : t.check tags (together evenRel (Ak 2)) = true)
    {a : Four ℝ} (ha : N4 a) :
    t.run E.real (weight x a) ≤ K V a.a a.b a.c a.d := by
  by_cases e : ∃ i, 0 < a.vec i
  · have hd := (ground_cost V evenModel ha.vec e).cross (whole _ _ hx.1 hx.2).1
    rw [mul_one] at hd
    apply hd.bound
    refine Tree.sound tags (together evenRel (Ak 2)) h.honest (π := id) (fun _ _ _ e => e) ?_ t hc
    intro i
    unfold tags weight
    split
    · refine cross_can (singleton V _ ha.vec _) (choice_cover hx _) ?_
      intro j k hj hk
      exact List.mem_map.mpr ⟨_,hk,Prod.ext (List.mem_singleton.mp hj).symm rfl⟩
    · exact Or.inl rfl
  · push Not at e
    rw [Tree.zero h.honest ?_]
    · exact evenModel.nonneg V _
    · intro i
      unfold weight
      split
      · rw [(e _).antisymm (ha.vec _),zero_mul]
      · rfl

theorem slopeGate_ok (hy : Box y) (hB : SlopeBank.Valid V y B)
    {u : Tr Term × Tr Term} (hu : Offers V y u)
    {t : Tree} (ht : slopeCheck t = true) :
    Edge V y (slopeGate B u.1 u.2 t) := by
  obtain ⟨x,r,hx,hr,he⟩ := hu
  obtain ⟨D,h⟩ := hB.attach hr he.2.1
  have l (i : ℕ) : Represents y (tagged u.1 i) (fun a => weight x a i) := by
    unfold tagged weight
    by_cases e : i < 16
    · simp only [ite_eq_left e]
      exact (basis_ok.vec _).times hy (Represents.scalar (incl_ok hx _))
    · simp only [ite_eq_right e]
      exact Represents.zero
  obtain ⟨k,v,hk,hv,H⟩ := h.run hy l t
  refine ⟨tail3 v,⟨hv.2.1,hv.2.2.1,hv.2.2.2⟩,?_⟩
  intro a b c d ha hb hc hd
  obtain ⟨e₁,e₂⟩ := Bool.and_eq_true_iff.mp ht
  let z : Four ℝ := ⟨a,0,0,0⟩
  let w : Four ℝ := ⟨0,b,c,d⟩
  have eq (i : ℕ) : weight x ⟨a,b,c,d⟩ i = weight x z i + weight x w i := by
    simp only [weight]
    split
    · generalize Fin.ofNat 4 (i/4) = j
      fin_cases j <;> simp [z,w,Four.vec]
    · simp
  have g := priced h he.1 (Tree.checked _ _ e₂) (a := ⟨a,b,c,d⟩) ⟨ha,hb,hc,hd⟩
  rw [add_run _ eq] at g
  have u := (add_le_add (first_full h he e₁ ha)
    ((le_add_of_nonneg_left hk.1).trans (H w ⟨le_rfl,hb,hc,hd⟩))).trans g
  simpa only [tail3,dot4,w,mul_zero,zero_add,add_assoc] using u

end
end Shannon.Adm.Partition

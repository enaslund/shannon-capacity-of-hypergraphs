module

public import Shannon.AdmBook

@[expose] public section

/-!
# Access to ordinary contacts

Each pair consists of a point of value one and a supporting form
attaining equality there. Each arm order
uses the same verified reference.
-/
namespace Shannon.Adm.Partition
open Tensor AdmCircuit

def coeff (x : Hint) (p : Frequency) (i : Fin 3) (k : ℕ) :=
  prod (frac (p.raw i) p.total) (atInv x (k+3))

def point (x : Hint) (r : Ref) : Tr Term :=
  ⟨atVar x (r.off+3),atVar x (r.off+1+3),
    if r.p.c = 0 then zero else if r.p.c = r.p.b then atVar x (r.off+1+3)
    else atVar x (r.off+2+3)⟩

def form (x : Hint) (r : Ref) : Tr Term :=
  ⟨coeff x r.p 0 r.off,coeff x r.p 1 (r.off+1),
    if r.p.c = 0 then zero else if r.p.c = r.p.b then coeff x r.p 1 (r.off+1)
    else coeff x r.p 2 (r.off+2)⟩

noncomputable def triple (x : Fin 3 → ℝ) : Tr ℝ := ⟨x 0,x 1,x 2⟩

lemma contact_lower {V : Global adm} {p : Frequency} {z : Fin 3 → ℝ}
    (h : Contact (Target.signed.price V) p.prob z) :
    Lower V (triple fun i => p.prob i / z i) := by
  intro a b c ha hb hc
  have hc' := h.support ![a,b,c] (by intro i; fin_cases i <;> simp [ha.le,hb.le,hc.le])
  simpa [triple,A,Fin.sum_univ_succ,div_mul_eq_mul_div,add_assoc] using hc'

def Book.ordinary (s : Book) (r : Ref) : Prop :=
  0 < r.p.total ∧ r.p.a ≠ 0 ∧
  lookup s.keys r.off = some (r.p,0) ∧ lookup s.keys (r.off+1) = some (r.p,1) ∧
  (r.p.c = 0 ∨ r.p.c = r.p.b ∨ lookup s.keys (r.off+2) = some (r.p,2))

instance (s : Book) (r : Ref) : Decidable (s.ordinary r) := by unfold Book.ordinary; infer_instance

def Book.letter (s : Book) (i : ℕ) : Ref :=
  (lookup s.refs i).getD ⟨⟨0,0,0⟩,0⟩

def pole : Tr Term := ⟨one,zero,zero⟩

def Book.offer (s : Book) (i : ℕ) : Tr Term × Tr Term :=
  let r := s.letter (i/2)
  if s.ordinary r then (choose (point s.hints r) i,choose (form s.hints r) i)
  else (pole,pole)

def Book.aux (s : Book) : ℕ → Tr Term
  | 0 => onUnit s.hints
  | i+1 => (s.offer i).1

def Offers (V : Global adm) (y : ℕ → ℝ) (t : Tr Term × Tr Term) :=
  ∃ x p, Tracks y t.1 x ∧ Tracks y t.2 p ∧ Touch V x p

variable {V : Global adm} {s : Book} {y : ℕ → ℝ} {f : Family}

lemma Offers.duo {t : Tr Term × Tr Term} (h : Offers V y t) : Duo V y t.1 := by
  obtain ⟨x,p,hx,_,h⟩ := h
  exact ⟨x,hx,h.1⟩

lemma Offers.lower {t : Tr Term × Tr Term} (h : Offers V y t) : Supports V y t.2 := by
  obtain ⟨x,p,_,hp,h⟩ := h
  exact ⟨p,hp,h.2.1⟩

lemma Offers.choose {a b : Tr Term} (h : Offers V y (a,b)) (i : ℕ) :
    Offers V y (choose a i,choose b i) := by
  unfold Partition.choose
  split
  · obtain ⟨u,p,⟨x,y,z⟩,⟨l,m,n⟩,⟨_,hx⟩,hp,he⟩ := h
    have hw : Tracks _ a.swap u.swap := ⟨x,z,y⟩
    refine ⟨u.swap,p.swap,hw,⟨l,n,m⟩,⟨(nn₃ hw).vec,?_⟩,?_,?_⟩
    · exact (A_swap V u.a u.c u.b).trans hx
    · intro a b c ha hb hc
      rw [A_swap V a b c]
      simpa only [Tr.swap,add_assoc,add_comm (p.c*b)] using hp a c b ha hc hb
    · simpa only [Tr.swap,add_assoc,add_comm (p.c*u.c)] using he
  · exact h

lemma pole_ok : Offers V y (pole,pole) := by
  have hx : Tracks y pole ⟨1,0,0⟩ := ⟨one_ok,zero_ok,zero_ok⟩
  refine ⟨_,_,hx,hx,⟨(nn₃ hx).vec,?_⟩,?_,by norm_num⟩
  · exact (base_unit V).2
  · intro a b c _ _ _
    simp only [one_mul,zero_mul,add_zero]
    exact Target.signed.lower V ![a,b,c] 0

lemma Live.ordinary_slot (h : Live V s y f) {p : Frequency}
    (ht : 0 < p.total) (hp : p.a ≠ 0) {k : ℕ} {i : Fin 3}
    (hs : s.keys[k]? = some (p,i)) :
    OK y (atVar s.hints (k+3)) (f p i) ∧
    OK y (coeff s.hints p i k) (p.prob i / f p i) := by
  obtain ⟨ha,hb⟩ := h.slot hs
  simp only [amount,hp,↓reduceIte] at ha hb
  refine ⟨ha,?_⟩
  rw [div_eq_mul_inv]
  exact (frac_ok ht).prod hb

lemma Live.ordinary_tracks (h : Live V s y f) {r : Ref} (hr : s.ordinary r) :
    Tracks y (point s.hints r) (triple (f r.p)) ∧
    Tracks y (form s.hints r) (triple (fun i => r.p.prob i / f r.p i)) := by
  simp only [Book.ordinary,lookup_eq] at hr
  obtain ⟨ht,hp,h₁,h₂,h₃⟩ := hr
  have hc := h.hf r.p ht
  simp only [IsContact,hp,↓reduceIte] at hc
  obtain ⟨u₁,v₁⟩ := h.ordinary_slot ht hp h₁
  obtain ⟨u₂,v₂⟩ := h.ordinary_slot ht hp h₂
  suffices h' :
      OK y (point s.hints r).c (f r.p 2) ∧
      OK y (form s.hints r).c (r.p.prob 2 / f r.p 2) from
    ⟨⟨u₁,u₂,h'.1⟩,⟨v₁,v₂,h'.2⟩⟩
  by_cases hz : r.p.c = 0
  · have hpz : r.p.prob 2 = 0 := by simp [Frequency.prob,Frequency.raw,hz]
    simp only [point,form,hz,↓reduceIte,hc.1.zero 2 hpz,hpz,zero_div]
    exact ⟨zero_ok,zero_ok⟩
  by_cases he : r.p.c = r.p.b
  · have heq : r.p.prob 2 = r.p.prob 1 := by simp [Frequency.prob,Frequency.raw,he]
    simp only [point,form,ite_eq_right hz,ite_eq_left he,← hc.2 he.symm,heq]
    exact ⟨u₂,v₂⟩
  · simp only [point,form,ite_eq_right hz,ite_eq_right he]
    exact h.ordinary_slot ht hp ((h₃.resolve_left hz).resolve_left he)

lemma Live.offer (h : Live V s y f) (i : ℕ) : Offers V y (s.offer i) := by
  unfold Book.offer
  dsimp only
  split
  next hr =>
    apply Offers.choose
    let p := (s.letter (i/2)).p
    have ht : 0 < p.total := hr.1
    have hp : p.a ≠ 0 := hr.2.1
    have hc := h.hf p ht
    simp only [IsContact,hp,↓reduceIte] at hc
    obtain ⟨ha,hb⟩ := h.ordinary_tracks hr
    refine ⟨_,_,ha,hb,⟨(nn₃ ha).vec,?_⟩,contact_lower hc.1,?_⟩
    · rw [show vec (triple (f p)) = f p by funext j; fin_cases j <;> rfl]
      exact hc.1.unit
    · have mul_eq (j : Sign) : p.prob j / f p j * f p j = p.prob j := by
        have hn : 0 ≤ p.prob j := by unfold Frequency.prob; positivity
        rcases hn.eq_or_lt with e|e
        · simp [← e]
        · exact div_mul_cancel₀ _ (e.trans_le (hc.1.le j)).ne'
      change p.prob 0 / f p 0 * f p 0 + p.prob 1 / f p 1 * f p 1 +
        p.prob 2 / f p 2 * f p 2 = 1
      rw [mul_eq,mul_eq,mul_eq]
      have he : (p.total:ℝ) / p.total = 1 := div_self (Nat.cast_pos.mpr ht).ne'
      simpa [Frequency.prob,Frequency.total,Frequency.raw,add_div] using he
  · exact pole_ok

lemma Live.aux (h : Live V s y f) (i : ℕ) : Duo V y (s.aux i) := by
  cases i with
  | succ j => exact (h.offer j).duo
  | zero =>
    have hx := h.var 2
    have hn := (h.pos 2).le
    refine ⟨⟨_,_,_⟩,⟨hx,hx,hx⟩,?_,?_⟩
    · intro j
      fin_cases j <;> exact hn
    · change A V (market V s f 2) (market V s f 2) (market V s f 2) = 1
      have he := A_scale V 1 1 1 (market V s f 2) hn
      rw [mul_one,exact_unit] at he
      rw [he,market]
      exact inv_mul_cancel₀ (by linarith [baseline] : capacity (Ak 2) ≠ 0)

end Shannon.Adm.Partition

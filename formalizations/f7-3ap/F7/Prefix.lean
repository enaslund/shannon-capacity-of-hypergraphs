module

public import F7.Graph

/-!
# Signed prefixes

An atom writes a fixed prefix and multiplies all following digits by c.
Membership in the path language and inequalities for an entire block are
separate from the tests comparing different blocks.
-/

@[expose] public section
namespace Shannon.Seven

structure Atom where
  p : Word
  c : F
  j : ℕ
  deriving Inhabited

def Atom.put (t : Atom) (w : Word) := t.p ++ dil t.c w

def Atom.on (t : Atom) (s : Set Word) : Set Word := t.put '' s
def Atom.cell (t : Atom) := t.on (state t.j)

lemma Atom.size (t : Atom) (w : Word) :
    (t.put w).length = t.p.length + w.length := by simp [put, dil_size]

lemma Atom.back {t : Atom} (hc : t.c ≠ 0) {x y z : Word}
    (h : ap (t.put x) (t.put y) (t.put z)) : ap x y z :=
  Signed.cancel hc (ap_suffix t.p h)

lemma Atom.lower (M : Market) {t : Atom} (hc : t.c ≠ 0) (s : Set Word) :
    M.price s * δ ^ t.p.length ≤ M.price (t.on s) := by
  refine M.map t.put _ (fun w h => ⟨w, h, rfl⟩) (fun _ _ _ _ _ _ => back hc) ?_
  exact fun w _ => (t.size w).trans (Nat.add_comm _ _)

def Atom.comp (t u : Atom) : Atom :=
  ⟨t.put u.p, t.c * u.c, u.j⟩

theorem Atom.put_comp (t u : Atom) (w : Word) :
    (t.comp u).put w = t.put (u.put w) := by
  have hd (c : F) (x y : Word) : dil c (x ++ y) = dil c x ++ dil c y :=
    List.map_append
  simp [comp, put, hd, dil_mul]

def Edge.atom (e : Edge) : Atom := ⟨[e.a], e.c, e.j⟩

/-- Starting with multiplier m, read the prescribed physical prefix and
check the final vertex and multiplier, or reach the free vertex. -/
def follows (j : ℕ) (c : F) (i : ℕ) (m : F) : Word → Bool
  | [] => decide ((i = 8 ∧ m ≠ 0) ∨ (i = j ∧ m = c))
  | a :: p => (edges i).any fun e => decide (a = m * e.a) && follows j c e.j (m*e.c) p

lemma follows_sound {j i : ℕ} {c m : F} {p w : Word} (h : follows j c i m p)
    (hw : Path j w) : ∃ v, Path i v ∧ p ++ dil c w = dil m v := by
  induction p generalizing i m with
  | nil =>
    simp only [follows, decide_eq_true_eq] at h
    rcases h with ⟨rfl, hm⟩ | ⟨rfl, rfl⟩
    · refine ⟨dil (m⁻¹*c) w, Path.free (by rw [dil_size]; exact hw.pos), ?_⟩
      rw [List.nil_append, dil_mul, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]
    · exact ⟨w, hw, rfl⟩
  | cons a p ih =>
    simp only [follows, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨e, he, rfl, hh⟩ := h
    obtain ⟨v, hv, eq⟩ := ih hh
    exact ⟨_, Path.step he hv, by rw [List.cons_append, eq, dil_cons, dil_mul]⟩

lemma Atom.inside {i : ℕ} {t : Atom} (h : follows t.j t.c i 1 t.p) : t.cell ⊆ state i := by
  rintro _ ⟨w, ⟨hw, hl⟩, rfl⟩
  obtain ⟨v, hv, eq⟩ := follows_sound h hw
  rw [dil_one] at eq
  change t.put w = v at eq
  exact ⟨eq.symm ▸ hv, by rw [size]; omega⟩

lemma state_free {i : ℕ} : state i ⊆ state 8 :=
  fun _ h => ⟨Path.free (lt_of_lt_of_le (by decide) h.2), h.2⟩

lemma state_nonempty {i : ℕ} (hi : i < 70) : (state i).Nonempty := by
  have step : (List.range 70).all fun k =>
      (edges k).any fun e => decide (e.j < 70) := by decide +kernel
  suffices h : ∀ n i : ℕ, i < 70 → ∃ w, Path i w ∧ n ≤ w.length from h 4 i hi
  intro n
  induction n with
  | zero => exact fun i _ => ⟨[1], .stop i, Nat.zero_le _⟩
  | succ n ih =>
    intro j hj
    obtain ⟨e, he, he'⟩ := List.any_eq_true.mp (List.all_eq_true.mp step j (List.mem_range.mpr hj))
    obtain ⟨w, hw, hl⟩ := ih e.j (of_decide_eq_true he')
    exact ⟨_, .step he hw, by simpa only [List.length_cons, dil_size] using Nat.succ_le_succ hl⟩

/-- Allow n arbitrary further graph digits after a given atom. -/
def Atom.extend (t : Atom) : ℕ → List Atom
  | 0 => [t]
  | n+1 => (edges t.j).flatMap fun e => (t.comp e.atom).extend n

lemma Atom.extension {t : Atom} {u : Word} (h : u ∈ t.cell) (n : ℕ) (hn : n ≤ 3) :
    ∃ a ∈ t.extend n, ∃ w, Path a.j w ∧ u = a.put w := by
  have ext (n : ℕ) (a : Atom) (x : Word) (p : Path a.j x) (l : n < x.length) :
      ∃ b ∈ a.extend n, ∃ y, Path b.j y ∧ a.put x = b.put y := by
    induction n generalizing a x with
    | zero => exact ⟨a, by simp [extend], x, p, rfl⟩
    | succ n ih =>
      obtain ⟨e, he, w, hw, rfl⟩ := p.split (by omega)
      rw [List.length_cons, dil_size] at l
      obtain ⟨b, hb, y, hy, eq⟩ := ih (a.comp e.atom) w hw (Nat.lt_of_succ_lt_succ l)
      rw [put_comp] at eq
      exact ⟨b, List.mem_flatMap.mpr ⟨e, he, hb⟩, y, hy, eq⟩
  obtain ⟨x, ⟨p, l⟩, rfl⟩ := h
  exact ext n t x p (by omega)

end Shannon.Seven

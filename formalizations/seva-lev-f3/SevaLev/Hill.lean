module

public import SevaLev.Design
public import SevaLev.Finite

/-!
# A 112-point cap in six dimensions

Use the ten masks as zero sets and give the other three coordinates
arbitrary signs. Add the 32 full sign vectors of even parity. A line
with two full vectors would force the two to differ in three signs.
-/

@[expose] public section
namespace Shannon.Lev.Hill

abbrev Sign := Fin 2
private abbrev Face (w : Fin 10 → Fin 6 → Sign) :=
  Σ i, {j // w i j ≠ 1} → Sign

private def mark (a : F) : Sign := if a = 0 then 1 else 0
private def sign : Sign → F := ![1,2]
private def even (v : Fin 5 → Sign) : Fin 6 → Sign := Fin.cons (∑ j, v j) v
private def full (v : Fin 5 → Sign) (j : Fin 6) := sign (even v j)

variable {w : Fin 10 → Fin 6 → Sign}

private def face (a : Face w) (j : Fin 6) :=
  if h : w a.1 j ≠ 1 then sign (a.2 ⟨j,h⟩) else 0

private lemma marks (a : Face w) (j) : mark (face a j) = w a.1 j := by
  unfold face
  split
  · rw [show ∀ b, mark (sign b) = 0 by decide]
    exact (show ∀ b : Fin 2, b ≠ 1 → 0 = b by decide) _ (by assumption)
  · simp_all [mark]

private def line (x y z : Fin 6 → F) := ∀ j, C3 (x j) (y j) (z j)

private lemma rotate {x y z} (h : line x y z) : line y z x :=
  fun j => (show ∀ a b c, C3 a b c → C3 b c a by unfold C3; decide) _ _ _ (h j)

private lemma agree : ∀ a b c, C3 (sign a) (sign b) (sign c) → a = b := by
  unfold C3; decide

private lemma faces (hw : IsCode S2 w) {a b c : Face w}
    (h : line (face a) (face b) (face c)) : a = b := by
  have f : ∀ x y z, C3 x y z → S2 (mark x) (mark y) (mark z) := by
    unfold C3 S2; decide
  obtain ⟨i,x⟩ := a
  obtain ⟨k,y⟩ := b
  obtain ⟨l,z⟩ := c
  obtain ⟨rfl,rfl⟩ := hw i k l fun j => by simpa only [marks] using f _ _ _ (h j)
  suffices x = y by rw [this]
  ext ⟨j,hj⟩ : 1
  have e := h j
  simp only [face, dite_eq_left hj] at e
  exact agree _ _ _ e

private lemma parity (v : Fin 5 → Sign) : ∑ j, even v j = 0 := by
  rw [Fin.sum_univ_succ]
  simp only [even, Fin.cons_zero, Fin.cons_succ]
  exact (show ∀ a : Sign, a + a = 0 by decide) _

private lemma code (hw : IsCode S2 w) (size : ∀ i, (∑ j, (w i j).val) = 3)
    (meet : ∀ i j, ∃ a, w i a = 1 ∧ w j a = 1) :
    IsCode C3 (Sum.elim (face (w := w)) full) := by
  have one (a b : Face w) u (h : line (face a) (face b) (full u)) : False := by
    obtain ⟨j,hj,hk⟩ := meet a.1 b.1
    have e := h j
    simp only [face, hj, hk, ne_eq, not_true_eq_false, dite_false, full] at e
    exact (show ∀ b, ¬ C3 0 0 (sign b) by unfold C3; decide) _ e
  have two (a : Face w) u v (h : line (face a) (full u) (full v)) : False := by
    have e (j) : even u j + even v j = w a.1 j := by
      rw [← marks a j]
      exact (show ∀ x b c, C3 x (sign b) (sign c) → b + c = mark x by
        unfold C3; decide) _ _ _ (h j)
    have odd : (∑ j, w a.1 j) = 1 := by
      calc
        _ = ∑ j, (w a.1 j).val • (1 : Sign) := Finset.sum_congr rfl fun j _ =>
          (show ∀ b : Sign, b = b.val • (1 : Sign) by decide) _
        _ = 1 := by rw [← Finset.sum_smul, size]; decide
    rw [← Finset.sum_congr rfl (fun j _ => e j), Finset.sum_add_distrib, parity, parity,
      add_zero] at odd
    exact (by decide : (0 : Sign) ≠ 1) odd
  have eq {u v t} (h : line (full u) (full v) (full t)) : u = v :=
    funext fun j => by
      simpa [even] using agree (even u j.succ) (even v j.succ) (even t j.succ) (h j.succ)
  rintro (a|a) (b|b) (c|c) h
  · exact ⟨congrArg Sum.inl (faces hw h), congrArg Sum.inl (faces hw (rotate h))⟩
  · exact (one a b c h).elim
  · exact (one c a b (rotate (rotate h))).elim
  · exact (two a b c h).elim
  · exact (one b c a (rotate h)).elim
  · exact (two b c a (rotate h)).elim
  · exact (two c a b (rotate (rotate h))).elim
  · exact ⟨congrArg Sum.inr (eq h), congrArg Sum.inr (eq (rotate h))⟩

theorem points : 112 ≤ maximumSize C3 6 := by
  obtain ⟨w,hw,size,meet⟩ := Design.ten_words
  have e (i) : Fintype.card {j // w i j ≠ 1} = 3 := by
    rw [Fintype.card_subtype_compl (fun j => w i j = 1), Fintype.card_subtype]
    have s := size i
    simp only [show ∀ b : Sign, b.val = if b = 1 then 1 else 0 by decide,
      Finset.sum_boole, Nat.cast_id] at s
    rw [s]
    rfl
  simpa [Face, Fintype.card_sigma, Fintype.card_fun, e] using
    size_bound C3_diag (code hw size meet)

theorem cap : 112 ≤ capacity C3 ^ 6 := by
  obtain ⟨ι,f,w,hw,e⟩ := attained C3_diag 6
  have h := points
  rw [e] at h
  exact le_trans (by exact_mod_cast h) (hw.card_le_capacity_pow C3_diag (by decide))

end Shannon.Lev.Hill

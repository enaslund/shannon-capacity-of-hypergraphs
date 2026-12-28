module

public import Shannon.FlowerGeomTags
public import Shannon.FlowerGeomTree
public import Shannon.AdmValCost

@[expose] public section

/-!
# Three nonempty tag masks

Each of the three masks 192, 64 and 128 is a letter of a restriction
of the binary square. Its price can be bounded directly or by first
paying for an additional four-corner tag. The latter calculation uses
nine cells of the twelve-letter product.
-/

noncomputable section
namespace Shannon.Flower.Mask

open Tensor Target

def beam : List ℕ := [192,64,128]

namespace Corner
open Region Adm.Partition
open Adm.Partition.Tree (leaf pair)

private def label : Fin 3 → ℕ := ![192,64,128]
private def shape : Model (Fin 3) :=
  ⟨fun i j k => Reads (label i) (label j) (label k),fun _ => ⟨rfl,rfl⟩⟩

private instance (i j k) : Decidable (shape.H i j k) := by
  unfold shape
  infer_instance

private def slot (n : ℕ) := (Fin.ofNat 3 (n/4),Fin.ofNat 4 n)
private def pt (i j : ℕ) := leaf (4*i+j)
private def plus := pair false 0
private def sun := pair true 0

private def plan :=
  sun (sun (pt 0 3) (pt 2 3)) (sun
    (sun (plus (pt 0 1) (pt 1 2)) (plus (pt 1 1) (sun (pt 0 0) (pt 2 0))))
    (plus (pt 1 0) (pt 2 1)))

variable {T : Graph} (V : Global T) {t w a b c d : ℝ}

private lemma estimate (ht : 0 < t) (hw : 0 < w) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (h : Adm.K V a b c d = 1) :
    Wide.cornerTag V t w a b c d ≤ shape.price V ![t*w,t,w] := by
  have p : Nonneg ![t*w,t,w] := by intro i; fin_cases i <;> simp <;> positivity
  have q : Nonneg ![a,b,c,d] := by intro i; fin_cases i <;> simp <;> positivity
  have x := (AdmVal.Budget.model V shape p).pair (AdmVal.Budget.model V Adm.evenModel q)
  have z := x.tree slot (R := together shape.H Adm.evenRel) (fun _ _ _ e => e)
    (t := plan) (by decide +kernel)
  have e {r : ℝ} (hr : 0 < r) : S V (t*w*r) (w*r) = w*r*S V t 1 := by
    rw [← S_mul V (mul_pos hw hr).le]
    ring_nf
  simp only [plan,sun,plus,pt,Adm.Partition.Tree.run,exactPrices,↓reduceIte] at z
  norm_num [cross,ground,slot,Fin.ofNat] at z
  change _ ≤ _ * Adm.K V a b c d at z
  rw [h,mul_one,e hd,e ha] at z
  exact z

private lemma price (ht : 0 < t) (hw : 0 < w) :
    Pay V (tagged t w 1) beam (shape.price V ![t*w,t,w]) := by
  refine node shape ![[192],[64],[128]] _ ?_ ?_ (by unfold shape; decide +kernel)
  · intro i
    fin_cases i
    · exact Region.point (x := 192) (by simp) (mul_pos ht hw) (by simp +decide [host,tagged])
    · exact Region.point (x := 64) (by simp) ht (by simp +decide [host,tagged])
    · exact Region.point (x := 128) (by simp) hw (by simp +decide [host,tagged])
  · decide

theorem beam_tagged (ht : 0 < t) (hw : 0 < w) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (h : Adm.K V a b c d = 1) :
    Pay V (tagged t w 1) beam (Wide.cornerTag V t w a b c d) := by
  refine (price V ht hw).lower ?_ (estimate V ht hw ha hb hc hd h)
  exact (mul_pos (mul_pos hw hd)
    (show 0 < S V t 1 from one_pos.trans_le (ordered.lower V ![t,1] 1))).trans_le
      (ordered.lower V ![_,_] 0)

theorem beam_plain (ht : 0 < t) (hw : 0 < w) :
    Pay V (tagged t w 1) beam (S V (S V (t*w) t) w) := by
  have a : Pay V (tagged t w 1) [192] (t*w) :=
    Region.point (x := 192) (by simp) (mul_pos ht hw) (by simp +decide [host,tagged])
  have b : Pay V (tagged t w 1) [64] t :=
    Region.point (x := 64) (by simp) ht (by simp +decide [host,tagged])
  have c : Pay V (tagged t w 1) [128] w :=
    Region.point (x := 128) (by simp) hw (by simp +decide [host,tagged])
  exact (a.ord b (by decide)).ord c (by decide +kernel)

end Corner
end Shannon.Flower.Mask

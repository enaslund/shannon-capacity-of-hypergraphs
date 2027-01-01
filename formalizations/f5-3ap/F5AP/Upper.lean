module

public import F5AP.Letters
public import F5AP.Markers

/-!
# Distinguished pairs

Each prescribed final set is a union of small rectangles. To put it
last, first remove rows and columns, then peel the remaining rectangle
in the given order. An integer 125a + b denotes the cell (a,b).
-/

@[expose] public section
noncomputable section
namespace Shannon.Five.Refined
open Tensor Grid

variable {T : Graph} {v : Global T} {d k p : ℕ} (K : Lines v d k p)

set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

def initPair : Plan :=
  rect [55] [92] ++
  rect [4,76,50,20,53,91,63,2,100] [75,100,103,111,17,24,121]

private def initPairOrder := cells
  [6717,6892,6899,6950,6975,6978,6986,6996,7967,9592,11467,11717,12592,13717,342,592,2342,5142,5149,
   5200,5217,5225,5228,5236,5246,5267,5274,5325,5342,5350,5353,5361,5371,6342,8142,8149,8200,8217,
   8225,8228,8236,8246,8392,8399,8450,8467,8475,8478,8486,8496,11267,11274,11325,11342,11350,11353,11361,
   11371,11642,11649,11700,11725,11728,11736,11746,13642,13649,13700,13725,13728,13736,13746,2267,2274,2325,2350,
   2353,2361,2371,2592]

lemma initPair_final :
    Final (K.room.prod K.room) (pts iR ×ˢ pts R) (area initPair) (36*k*(36*k)) (64*k*k) := by
  exact carve K iR R
    [5,110,29,1,101,103,32,73,17,106,6,115,38,57,56,114,107,86]
    [55,41,67,42,65,18,90,93,109,4,76,50,20,53,91,63,2,100]
    [40,20,64,36,11,13,67,83,16,27,0,41,73,90,51,88,91,98,37,85,30,52,19,77,39,10,101,28]
    [92,75,100,103,111,17,24,121]
    initPairOrder
    (cells [6967,575,600,603,611,517,524,621,9575,9600,9603,9611,9517,9524,9621,6325,6350,6353,6361,
            6267,6274,6371,2575,2600,2603,2611,2517,2524,2621,6700,6725,6728,6736,6642,6649,6746,11450,11475,
            11478,11486,11392,11399,11496,7950,7975,7978,7986,7892,7899,7996,325,350,353,361,267,274,371,
            12575,12600,12603,12611,12517,12524,12621])
    initPair 64 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def rPair : Plan :=
  rect [73] [92] ++
  rect [75,100,103,111,17,24,121] [75,100,103,111,17,24,121]

private def rPairOrder := cells
  [3092,9142,9149,9200,9225,9228,9236,9246,11017,11024,11075,11100,11103,11111,11121,11517,11524,11575,11600,
   11603,11611,11621,12642,12649,12700,12725,12728,12736,12746,2217,3517,3524,3575,3600,3603,3611,3621,3767,
   3774,3825,3850,3853,3861,3871,4642,4649,4700,4725,4728,4736,4746,6517,6524,6575,6600,6603,6611,
   6621,9642,9649,9700,9717,9725,9728,9736,9746,15217,2392,2399,2450,2475,2478,2486,2496,4892,4899,
   4950,4967,4975,4978,4986,4996,13967,1267,1274,1325,1342,1350,1353,1361,1371,4717,6592,11592,12592,
   12967,2467,3842,9467,11092,12717,3592]

lemma rPair_final :
    Final (K.room.prod K.room) (pts R ×ˢ pts R) (area rPair) (36*k*(36*k)) (50*k*k) := by
  exact carve K R R
    [40,20,64,36,11,13,67,83,16,27,0,41,90,51,91,98,85]
    [73,92,88,52,75,37,101,28,30,19,77,39,10,100,103,111,17,24,121]
    [40,20,64,36,11,13,67,83,16,27,0,41,73,90,51,88,91,98,37,85,30,52,19,77,39,10,101,28]
    [92,75,100,103,111,17,24,121]
    rPairOrder
    (cells [9217,9450,9475,9478,9486,9392,9399,9496,12575,12600,12603,12611,12517,12524,12621,12950,12975,12978,12986,
            12892,12899,12996,13950,13975,13978,13986,13892,13899,13996,2200,2225,2228,2236,2142,2149,2246,3075,3100,
            3103,3111,3017,3024,3121,15200,15225,15228,15236,15142,15149,15246])
    rPair 50 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sPair : Plan :=
  rect [57] [75,30] ++
  rect [50,105,76,117,124,102] [100,103,111,17,24,121,91] ++
  rect [54] [75,100,103,111,17,24,121] ++
  rect [73] [51,37]

private def sPairOrder := cells
  [7149,7176,7216,7223,7225,7228,10774,10801,10841,10850,13176,13200,13223,13801,13825,5024,5051,5091,5100,
   6301,7142,7162,7202,7210,7226,7236,7246,9149,9216,9225,9551,11426,11774,11801,11825,11841,11850,12801,
   12825,13153,13162,13210,13226,13778,14399,14466,14475,14676,4274,4301,4325,4341,4350,4649,4676,4700,4716,
   4725,5551,6801,6841,7135,7144,7153,7164,10767,10827,10835,10848,10851,10853,10861,12778,13155,13202,13399,
   13466,13475,13774,13841,13850,14426,14450,14700,15551,10760,10787,10789,10825,11399,11466,11475,13144,13164,13426,
   13450,13848,5017,5075,5098,5101,5103,5524,5575,5591,5600,9200,9223,9575,11450,11778,11848,13135,13787,
   13835,14473,15575,4278,4348,4653,4723,5037,5085,6325,6348,6848,9598,11473,11787,11835,12848,13473,14403,
   14653,14723,15598,4287,4335,4662,4710,4726,5598,6287,6335,6351,6787,6835,9210,9226,9537,9585,11412,
   11460,11851,12787,12835,13403,14412,14460,14476,14662,14710,15537,15585,4351,5528,5537,5585,6278,6851,9601,
   10778,11403,12780,12851,13412,13460,13476,13780,13851,14726,15601,5028,5111,5601,6778,9153,9236,9528,11476,
   11780,11861,14486,15528,4280,4361,4655,4736,5010,6780,9142,9228,11767,11853,13486,13861,14392,14405,14478,
   14655,15530,5030,9155,10769,10780,10871,11486,12769,12827,13405,13769,13827,5019,5077,5121,5530,5611,6280,
   6327,9202,9246,9530,9577,11405,11452,11871,14496,14702,4371,4644,4702,4746,5039,5577,6269,6289,6769,
   6827,9135,9144,9164,9519,9539,11394,11760,11789,13496,13871,14385,14394,14414,14644,15519,15577,4260,4267,
   4269,4327,4353,4635,4642,4728,5519,6260,11496,11769,12789,13385,13392,13394,13452,13478,13760,13767,13853,
   14452,5621,9510,11392,11414,11478,11827,13414,13789,14664,4289,4664,5539,6789,11385,14635,15539,5510,5517,
   5603,6760,12760,15510]

lemma sPair_final :
    Final (K.room.prod K.room) (pts sR ×ˢ pts R) (area sPair) (36*k*(36*k)) (53*k*k) := by
  exact carve K sR R
    [118,47,88,36,45,41,58,71,114,72,51,63,83,99,123,46,55]
    [57,86,40,73,94,34,37,115,107,91,44,110,105,102,76,50,117,54,124]
    [40,20,64,36,11,13,67,83,16,27,0,41,73,90,88,92,52]
    [51,75,98,37,85,101,28,30,19,77,39,10,100,103,111,17,24,121,91]
    sPairOrder
    (cells [7200,7155,9176,9162,13225,13228,13236,13142,13149,13246,13216,12850,12853,12861,12767,12774,12871,12841,9600,
            9603,9611,9517,9524,9621,9591,6350,6353,6361,6267,6274,6371,6341,14725,14728,14736,14642,14649,14746,
            14716,6825,6850,6853,6861,6767,6774,6871,15600,15603,15611,15517,15524,15621,15591])
    sPair 53 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def cPair : Plan :=
  rect [95] [71] ++
  rect [72,73,29] [97,66,7,81,86,118,120]

private def cPairOrder := cells
  [3696,3715,9071,9090,9196,9215,11972,2696,2722,3071,3097,3669,3683,3710,3739,9044,9058,9085,9114,
   9169,9183,9210,9239,11933,11956,11960,11989,11992,11995,2715,3090,3628,3665,3667,3698,3742,9003,9040,
   9042,9073,9117,9128,9165,9167,9198,9242,11878,11882,11937,11948,11961,11965,2669,2706,3044,3081,3687,
   9062,9187,11889,11915,11917,11919,11941,11993,2632,2667,2683,2687,2691,2710,2711,2739,2742,2743,2745,
   3007,3042,3058,3062,3066,3085,3086,3114,3117,3118,3120,3639,9014,9139,2628,2639,2665,2698,3003,
   3014,3040,3073]

lemma cPair_final :
    Final (K.room.prod K.room) (pts C ×ˢ pts V) (area cPair) (36*k*(36*k)) (22*k*k) := by
  exact carve K C V
    [15,91,84,3,43,107,16,58,0,26,53,97,22,71,75,52,66,124,25,120,61,81,2,18,112,40,39,67,118,33]
    [95,24,21,72,73,29]
    [74,55,89,10,113,61,49,104,21,68,48,93,31,123,12,116]
    [71,90,97,58,114,85,3,40,42,73,117,62,14,44,7,66,81,86,118,120]
    cPairOrder
    (cells [11946,9097,9007,9066,9081,9086,9118,9120,9222,9132,9191,9206,9211,9243,9245,3722,3632,3691,3706,
            3711,3743,3745])
    cPair 22 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def vPair : Plan :=
  rect [114] [71] ++
  rect [44,7,66,81,86,118,120] [44,7,66,81,86,118,120]

private def vPairOrder := cells
  [5571,8321,10196,10821,14294,14316,14331,14336,14368,14370,14669,14691,14706,14711,14743,14745,14821,15071,946,
   1821,7794,7816,7821,7831,7836,7868,7870,9169,9191,9196,9206,9211,9243,9245,14257,14632,14696,1794,
   1816,1831,1836,1868,1870,7757,9132,1757]

lemma vPair_final :
    Final (K.room.prod K.room) (pts V ×ˢ pts V) (area vPair) (36*k*(36*k)) (50*k*k) := by
  exact carve K V V
    [74,55,89,10,113,61,49,104,21,68,48,93,31,123,12,71,97,116,58,90,85,40,42,3]
    [114,73,117,62,14,44,7,66,81,86,118,120]
    [74,55,89,10,113,61,49,104,21,68,48,93,31,123,12,97,116,58,85,114,3,90,73,117,62,14,40,42]
    [71,44,7,66,81,86,118,120]
    vPairOrder
    (cells [14321,5544,5507,5566,5581,5586,5618,5620,919,882,941,956,961,993,995,8294,8257,8316,8331,
            8336,8368,8370,10169,10132,10191,10206,10211,10243,10245,10794,10757,10816,10831,10836,10868,10870,14794,14757,
            14816,14831,14836,14868,14870,15044,15007,15066,15081,15086,15118,15120])
    vPair 50 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Shannon.Five.Refined

/-!
## The two kinds of repeating position

The same extension is used with two orientations of the data. In the
second row the old outside alphabet V becomes the ordinary alphabet.
-/

namespace Shannon.Five.Refined
open Tensor Stage

variable {T : Graph} {v : Global T} {d k p : ℕ} (K : Lines v d k p)

local macro "test" : tactic => `(tactic|
  (try simp only [← pts_append]
   exact checked (by decide +kernel)))

lemma atom (i : ℕ) : K.room.Pays (pts [i]) k :=
  ⟨K.toScale.sub _,K.one.trans (one_le_val _ (x := pt i) ⟨i,by simp,rfl⟩)⟩

lemma r_position :
    Position K.room (pts R) (pts [53]) (pts [2]) (pts V)
      (pts rX.flatten) (pts rY) (pts rZ) k p := by
  have f := (K.toScale.front (l := rY) (t := rZ) (by decide +kernel)).cut
    (K.toScale.plain rZ (by decide +kernel))
  have h := K.front rX 21 1 (t := rY++rZ) (by decide +kernel)
  rw [pts_append,one_mul] at h
  refine ⟨K.toScale.plain R (by decide +kernel),K.toScale.plain V (by decide +kernel),
    atom K 53,atom K 2,
    h.cut f.pays,f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> test

lemma v_position :
    Position K.room (pts V) (pts [69]) (pts [41]) (pts L)
      (pts vX.flatten) (pts vY) (pts vZ) k p := by
  have f := (K.toScale.front (l := vY) (t := vZ) (by decide +kernel)).cut
    (K.toScale.plain vZ (by decide +kernel))
  have h := K.front vX 21 1 (t := vY++vZ) (by decide +kernel)
  rw [pts_append,one_mul] at h
  refine ⟨K.toScale.plain V (by decide +kernel),K.toScale.plain L (by decide +kernel),
    atom K 69,atom K 41,
    h.cut f.pays,f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> test

lemma r_final : Final K.room (pts R) (pts rg) (36*k) (7*k) :=
  Final.list K.toScale R (R.take 29) rg 36 (by decide +kernel)

lemma v_final : Final K.room (pts V) (pts vg) (36*k) (7*k) :=
  Final.list K.toScale V (V.take 29) vg 36 (by decide +kernel)

lemma r_guard : Apart (pts [53] ∪ pts [2]) (pts rg) (pts R) := by test
lemma v_guard : Apart (pts [69] ∪ pts [41]) (pts vg) (pts V) := by test

lemma r_pair : Apart (live (pts R) (pts rg) (pts [53] ∪ pts [2]) (pts [53]) (pts [2]) (pts rZ))
    (Grid.area rPair) (pts R ×ˢ pts R) := by
  simp only [live,rPair,Grid.area_append,Grid.area_rect,← pts_append]
  repeat' first | apply Apart.union | apply Apart.left
  all_goals first | apply Apart.fst; test | apply Apart.snd; test

lemma v_pair : Apart (live (pts V) (pts vg) (pts [69] ∪ pts [41]) (pts [69]) (pts [41]) (pts vZ))
    (Grid.area vPair) (pts V ×ˢ pts V) := by
  simp only [live,vPair,Grid.area_append,Grid.area_rect,← pts_append]
  repeat' first | apply Apart.union | apply Apart.left
  all_goals first | apply Apart.fst; test | apply Apart.snd; test

lemma i_pair : Apart (live (pts iR) (pts iG) (pts iM) (pts [53]) (pts [2]) (pts rZ))
    (Grid.area initPair) (pts iR ×ˢ pts R) := by
  simp only [live,initPair,Grid.area_append,Grid.area_rect]
  repeat' first | apply Apart.union | apply Apart.left
  all_goals first | apply Apart.fst; test | apply Apart.snd; test

lemma s_pair : Apart (live (pts sR) (pts sG) (pts sM) (pts [53]) (pts [2]) (pts rZ))
    (Grid.area sPair) (pts sR ×ˢ pts R) := by
  simp only [live,sPair,Grid.area_append,Grid.area_rect]
  repeat' first | apply Apart.union | apply Apart.left
  all_goals first | apply Apart.fst; test | apply Apart.snd; test

lemma c_pair :
    Apart (live (pts C) (pts [72,73,29]) (pts [56,19,28,13]) (pts [69]) (pts [41]) (pts vZ))
      (Grid.area cPair) (pts C ×ˢ pts V) := by
  simp only [live,cPair,Grid.area_append,Grid.area_rect]
  repeat' first | apply Apart.union | apply Apart.left
  all_goals first | apply Apart.fst; test | apply Apart.snd; test

end Shannon.Five.Refined

/-!
## The two upper triangular matrices

The main period takes seven positions followed by the three-marker
position. The auxiliary period uses eight positions with the first digit
nonzero. Its first room is charged only for the restricted space.
-/

namespace Shannon.Five
open Tensor

variable {T : Graph} {v : Global T} {d e k p a g w : ℕ}

namespace Room

variable {R : Room v d} {A B U : Set R.α}

abbrev crop (R : Room v d) (U : Set R.α) (h : val v U ≤ e * R.unit) : Room v e where
  α := R.α
  space := U
  unit := R.unit
  pos := R.pos
  bound := h

lemma Pays.crop (ha : R.Pays A a) (h : val v U ≤ e * R.unit) (hi : A ⊆ U) :
    (R.crop U h).Pays A a := ⟨hi,ha.le⟩

lemma _root_.Shannon.Five.Order.crop (o : Order R A B a) (h : val v U ≤ e * R.unit) (hi : A ⊆ U) :
    Order (R.crop U h) A B a := by
  induction o with
  | one ha e => exact .one (ha.crop h hi) e
  | cons _ _ e ih ik =>
    exact .cons (ih (Set.Subset.trans Set.subset_union_left hi))
      (ik (Set.Subset.trans Set.subset_union_right hi)) e

lemma _root_.Shannon.Five.Final.crop (o : Final R A B a g)
    (h : val v U ≤ e * R.unit) (hi : A ⊆ U) : Final (R.crop U h) A B a g := by
  obtain ⟨D,i,rfl,rfl,t⟩ := o
  exact ⟨D,i,rfl,rfl,t.front.crop h (Set.Subset.trans Set.subset_union_left hi),
    t.back.crop h (Set.Subset.trans Set.subset_union_right hi),t.sep⟩

end Room

namespace Refined

variable (K : Lines v d k p)

def star (k w d : ℕ) := Mat.up (28*k+w) (3*k) (36*k) d

lemma star_valid (hw : w*K.unit ≤ Seven.bound) : Mat.Valid v (star k w d) := by
  have e : K.room.Pays (pts ([124] ++ Seven.letters)) (k+w) := by
    rw [pts_append]
    have g : K.room.Pays (pts Seven.letters) w :=
      ⟨K.toScale.sub _,hw.trans (Seven.lower v)⟩
    refine ⟨Set.union_subset (K.toScale.sub _) g.sub,?_⟩
    rw [Nat.cast_add, add_mul]
    exact (add_le_add (atom K 124).le g.le).trans
      (val_endpoint v (checked (by decide +kernel)) (checked (by decide +kernel))
        (checked (by decide +kernel)))
  have f := K.toScale.pref (l := headStar) e (by decide +kernel) (by decide +kernel)
  have q := (K.toScale.upper (l := mStar) f (K.toScale.plain vStar (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).step
  rw [show headStar.length*k+(k+w) = 28*k+w by change 27*k+(k+w) = _; ring] at q
  exact q

def initial (k p d : ℕ) := Prices.add k p d (64*k*k) ⟨d,36*k,2*k,2*k,36*k,9*k⟩

def seven (k p d : ℕ) :=
  ((((initial k p d).two k p d).two k p d).add k p d 0).mat

include K in
lemma pair_run (hp : 3*k ≤ p) {x} (h : Run v x) : Run v (x.two k p d) :=
  h.two (r_position K) hp (r_final K) r_guard (rPair_final K) r_pair

include K in
lemma seven_valid (hp : 3*k ≤ p) : Mat.Valid v (seven k p d) := by
  have a : Run v (initial k p d) := Run.start
    (K.toScale.plain iM (by decide)) (checked (by decide +kernel))
    (Final.list K.toScale iR (iR.take 27) iG 36 (by decide +kernel))
    (checked (by decide +kernel)) (K.toScale.plain iV (by decide +kernel))
    (by rw [← pts_append]; exact checked (by decide +kernel))
    (r_position K) hp (initPair_final K) i_pair
  exact (pair_run K hp (pair_run K hp a)).last (r_position K) hp

def limited (k p d e : ℕ) :=
  Prices.add k p d (53*k*k) ⟨e,36*k,2*k,2*k,32*k+p,7*k⟩

def eight (k p d e : ℕ) :=
  ((((limited k p d e).two k p d).two k p d).two k p d).mat

def restricted := digits nz ×ˢ digits full ×ˢ digits full

lemma inside {l} (h : l.all (fun i => nz (pt i).1) = true) : pts l ⊆ restricted := by
  rw [List.all_eq_true] at h
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨h i hi,rfl,rfl⟩

lemma eight_valid (hp : 3*k ≤ p) (he : val v restricted ≤ e*K.unit) :
    Mat.Valid v (eight k p d e) := by
  have h := Final.list K.toScale sR (sR.take 29) sG 36 (by decide +kernel)
  have hi : pts sR ⊆ restricted := inside (by decide +kernel)
  have ht := h.crop he hi
  have q := K.pay sV 32 1 (by decide +kernel)
  rw [one_mul] at q
  have hq := q.crop he (inside (by decide +kernel))
  have hb : val v (restricted ×ˢ K.room.space) ≤ (e*d : ℕ)*(K.room.prod K.room).unit := by
    rw [val_prod,Nat.cast_mul]
    change _ ≤ _ * (K.unit * K.unit)
    rw [mul_mul_mul_comm]
    exact mul_le_mul he K.room.bound (val_nonneg _ _) ((val_nonneg _ _).trans he)
  have r := (sPair_final K).crop hb (Set.prod_mono hi (K.toScale.sub _))
  have a : Run v (limited k p d e) := Run.start
    ((K.toScale.plain sM (by decide)).crop he (inside (by decide +kernel)))
    (checked (by decide +kernel)) ht (checked (by decide +kernel)) hq
    (by rw [← pts_append]; exact checked (by decide +kernel))
    (r_position K) hp r s_pair
  exact (pair_run K hp (pair_run K hp (pair_run K hp a))).valid

end Refined
end Shannon.Five

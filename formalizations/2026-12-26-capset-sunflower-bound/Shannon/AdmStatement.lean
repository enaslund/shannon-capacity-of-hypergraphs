module

public import Shannon.AdmBridge

@[expose] public section

/-!
# Adding the accounts of independent calculations

Each calculation is summarized by its charges and by the multiplicities
prepaid on its outputs. The latter have no physical variables and no
constant term. All accounts are added as packed integers, with a common
bound on their digits checked at the end.
-/

namespace Shannon.Adm.Partition
open Tensor AdmCircuit Reverse Reverse.Digits

private lemma pack_plus (b n : ℕ) (f g : ℕ → ℕ) :
    Digits.pack b n (fun i => f i + g i) = Digits.pack b n f + Digits.pack b n g := by
  simp [Digits.pack,add_mul,Finset.sum_add_distrib]

def columns {n : ℕ} (p q : Column n) : Column n :=
  ⟨fun i => p.exacts i + q.exacts i,p.data + q.data,p.high + q.high,
    fun i => Nat.add_le_add (p.bounded i) (q.bounded i),
    by rw [p.spec,q.spec,pack_plus]⟩

def vaults (p q : Vault) : Vault :=
  ⟨fun i k => p.rows i k + q.rows i k,p.data + q.data,p.high + q.high,
   fun i k => Nat.add_le_add (p.bounded i k) (q.bounded i k),by
    simp only [p.spec,q.spec,encode,pack_plus]⟩

def combineBills (a b : Ledger) : Ledger :=
  ⟨columns a.pos b.pos,columns a.neg b.neg,vaults a.pending b.pending,
    a.credit+b.credit,a.debit+b.debit⟩

lemma combineBills_value (a b : Ledger) (y : ℕ → ℝ) :
    (combineBills a b).value y = a.value y + b.value y := by
  have sum (i) : Ledger.contribution y i ((combineBills a b).base i) =
      Ledger.contribution y i (a.base i) + Ledger.contribution y i (b.base i) := by
    simp only [Ledger.contribution,Ledger.base,combineBills,columns,Nat.cast_add]
    ring
  have due (i) : Reverse.total ((combineBills a b).pending.rows i) (row y i) =
      Reverse.total (a.pending.rows i) (row y i) + Reverse.total (b.pending.rows i) (row y i) := by
    simp [Reverse.total,Reverse.due,combineBills,vaults,add_mul,Finset.sum_add_distrib]
  simp only [Ledger.value,sum,due,Finset.sum_add_distrib]
  simp only [combineBills,Nat.cast_add]
  ring

structure Report where
  credit : ℕ
  debit : ℕ
  pos : ℕ
  neg : ℕ
  pending : ℕ
  top : ℕ

def report (a : Ledger) : Report :=
  ⟨a.credit,a.debit,a.pos.data,a.neg.data,a.pending.data,
    a.pos.high+a.neg.high+a.pending.high⟩

namespace Report

def blank : Report := ⟨0,0,0,0,0,0⟩

def combine (p q : Report) : Report :=
  ⟨p.credit+q.credit,p.debit+q.debit,p.pos+q.pos,p.neg+q.neg,
    p.pending+q.pending,p.top+q.top⟩

lemma combine_report (a b : Ledger) :
    report (combineBills a b) = (report a).combine (report b) := by
  simp only [report,combine,combineBills,columns,vaults]
  congr 1
  omega

def agrees (p q : Report) :=
  p.credit = q.credit ∧ p.debit = q.debit ∧ p.pos = q.pos ∧ p.neg = q.neg ∧
    p.pending = q.pending ∧ p.top < limit ∧ q.top < limit

instance (p q : Report) : Decidable (agrees p q) := by unfold agrees; infer_instance

lemma bounded {a : Ledger} (h : (report a).top < limit) :
    a.pos.high < limit ∧ a.neg.high < limit ∧ a.pending.high < limit := by
  simp only [report] at h
  omega

lemma same_pending {a b : Ledger} (ha : (report a).top < limit)
    (hb : (report b).top < limit) (eq : (report a).pending = (report b).pending)
    {i : ℕ} (hi : i < 2^16) (f : ℕ → ℝ) :
    Reverse.total (a.pending.rows i) f = Reverse.total (b.pending.rows i) f := by
  apply Finset.sum_congr rfl
  intro k hk
  have g := Finset.mem_range.mp hk
  rw [Reverse.due,Reverse.due,← Vault.fetch_eq a.pending hi g,← Vault.fetch_eq b.pending hi g]
  simp only [Vault.fetch,(bounded ha).2.2,(bounded hb).2.2,ite_true,
    show a.pending.data = b.pending.data from eq]

lemma agrees_value {a b : Ledger} (h : (report a).agrees (report b)) (y : ℕ → ℝ) :
    a.value y = b.value y := by
  obtain ⟨hc,hd,hp,hn,hq,ha,hb⟩ := h
  have p := bounded ha
  have q := bounded hb
  simp only [report] at hc hd hp hn
  unfold Ledger.value
  refine congrArg₂ (·+·) (congrArg₂ (·+·) (by rw [hc,hd]) ?_) ?_
  · apply Finset.sum_congr rfl
    intro i hi
    have g := Finset.mem_range.mp hi
    simp only [Ledger.base,← Column.read_eq _ g]
    simp only [Column.read,p.1,p.2.1,q.1,q.2.1,ite_true,hp,hn]
  · exact Finset.sum_congr rfl fun _ hi => same_pending ha hb hq (Finset.mem_range.mp hi) _

def fee (p : Report) : ℕ → ℕ
  | 0 => 0
  | i+1 => Ledger.gap (get width p.pos i,get width p.neg i) + fee p i

lemma fee_eq {a : Ledger} (ha : (report a).top < limit) (n : ℕ) :
    fee (report a) n = a.losses n := by
  have p := bounded ha
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fee,Ledger.losses,ih]
    simp only [report,Column.read,p.1,p.2.1,ite_true]

def wins (p q : Report) :=
  p.top < limit ∧ q.top < limit ∧ q.credit = 0 ∧ q.debit = 0 ∧ q.pos = 0 ∧ q.neg = 0 ∧
  p.pending = q.pending ∧ p.credit > p.debit + Tangent.radius * p.fee (2^12)

instance (p q : Report) : Decidable (wins p q) := by unfold wins; infer_instance


lemma impossible {a b : Ledger} {y : ℕ → ℝ} (hy : Bounded y) (h : a.value y ≤ b.value y)
    (e : (report a).wins (report b)) : False := by
  obtain ⟨ha,hb,hc,hd,hp,hn,hq,hg⟩ := e
  have p := bounded hb
  have s₁ : (∑ i ∈ Finset.range (2^12), Ledger.contribution y i (b.base i)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have g := Finset.mem_range.mp hi
    simp only [Ledger.base,← Column.read_eq _ g]
    simp only [report] at hp hn
    simp [Column.read,p.1,p.2.1,hp,hn,Digits.get,Ledger.contribution]
  have s₂ :
      (∑ i ∈ Finset.range (2^16), Reverse.total (a.pending.rows i) (row y i)) =
      ∑ i ∈ Finset.range (2^16), Reverse.total (b.pending.rows i) (row y i) :=
    Finset.sum_congr rfl fun _ hi => same_pending ha hb hq (Finset.mem_range.mp hi) _
  rw [Ledger.value,Ledger.value,s₁,←s₂] at h
  have u := le_of_add_le_add_right h
  simp only [report] at hc hd
  simp only [hc,hd,Nat.cast_zero,sub_zero,add_zero] at u
  rw [fee_eq ha,Ledger.losses_eq _ le_rfl] at hg
  have v : (a.debit:ℝ) + (Tangent.radius:ℝ)*
      (∑ i ∈ Finset.range (2^12), (Ledger.gap (a.base i):ℝ)) < a.credit := by
    simp only [report] at hg
    exact_mod_cast hg
  have k := Finset.sum_le_sum (s := Finset.range (2^12))
    (fun i _ => Ledger.gap_bound hy (a.base i) i)
  simp only [Finset.sum_neg_distrib,← Finset.mul_sum] at k
  linarith only [u,v,k]

end Report

/-- A transfer adds a contiguous range of globally named estimates.
The accounting inequality continues to hold when later estimates are added. -/
def Transfer (s : Book) (c : Catalog) (a : Store) (m n : ℕ) (p q : Report) :=
  m ≤ n ∧ ∀ {V : Global adm} {y : ℕ → ℝ} {f : Family} {d : PlusFamily} {w : World},
  capacity (Ak 2) ≤ 1.929389206059749833994664655182 →
  ∀ h : Live V s y f, h.Corners c.contacts d →
  (∀ z, Agrees y z → MatchWorld V s z w) → Known V w a m y →
    ∃ z, Preserves m y z ∧ Known V w a n z ∧
      ∀ u, Preserves n z u →
        ∃ b r : Ledger, report b = p ∧ report r = q ∧ b.value u ≤ r.value u

namespace Transfer
variable {s : Book} {c : Catalog} {a : Store} {m n k : ℕ} {p q r t : Report}

theorem append (e : Transfer s c a m n p q) (g : Transfer s c a n k r t) :
    Transfer s c a m k (p.combine r) (q.combine t) := by
  refine ⟨e.1.trans g.1,?_⟩
  intro V y f d w bad h l world h₀
  obtain ⟨z,hz,h₁,t₁⟩ := e.2 bad h l world h₀
  have w₁ : ∀ u, Agrees z u → MatchWorld V s u w :=
    fun u h => world _ fun i => (h i).trans (hz.1 i)
  obtain ⟨v,hv,h₂,t₂⟩ := g.2 bad (h.change hz.1) (l.change hz.1) w₁ h₁
  refine ⟨v,hz.chain hv e.1,h₂,fun u hu => ?_⟩
  obtain ⟨b₁,r₁,hb₁,hr₁,q₁⟩ := t₁ _ (hv.chain hu g.1)
  obtain ⟨b₂,r₂,hb₂,hr₂,q₂⟩ := t₂ u hu
  exact ⟨combineBills b₁ b₂,combineBills r₁ r₂,
    by rw [Report.combine_report,hb₁,hb₂],by rw [Report.combine_report,hr₁,hr₂],
    by rw [combineBills_value,combineBills_value]; exact add_le_add q₁ q₂⟩

theorem lower (e : Transfer s c a 0 n p q) (g : p.wins q) :
    1.929389206059749833994664655182 < capacity (Ak 2) := by
  obtain ⟨V⟩ := global_exists adm
  obtain ⟨y,f,d,h,l,_⟩ := joint_live V s c.contacts
  obtain ⟨w,world⟩ := h.world
  by_contra! bad
  obtain ⟨z,hz,_,q⟩ := e.2 bad h l world (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
  obtain ⟨b,r,rfl,rfl,hb⟩ := q z (Preserves.same _ _)
  exact Report.impossible (h.change hz.1).box hb g

end Transfer
end Shannon.Adm.Partition

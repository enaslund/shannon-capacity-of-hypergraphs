module

public import Shannon.PairRate

@[expose] public section

/-! # Certifying the primary and auxiliary price profiles -/

namespace Shannon.Row
open Set Settings

structure Profile where
  T : Table
  k : ℕ
  R : Formula
  δ : Exact

namespace Profile
variable (F : Profile) (G : Table) (l : ℕ) (p : Params) (γ : Exact)

def K := Exact.natural F.k / 1000
def book := (⟨p,F.R,F.T,G,γ,F.K,Exact.natural l / 1000,F.δ⟩ : Book)
def zero : Instrument := ⟨F.T,F.K,0⟩
def beginSplit : Register := ⟨F.book Plane.splitTable 2000 first 1,F.zero⟩
def endSplit : Register := ⟨F.book F.T F.k second second.t,F.zero⟩
def combined : Register := ⟨F.book Plane.singleTable 2000 secondary 1,Plane.together⟩

def core := F.T.check && F.T.control 1300 F.k &&
  decide (F.T.w F.T.n = 1000000000) && Exact.lt 0 F.δ &&
  Exact.le (17/100) (F.T.atValue (-2/5)) && F.R.smooth

def numbers :=
  Exact.le 1 p.c && Exact.le p.g (1/4) &&
  Exact.le (18/100) (F.T.atValue (p.A (-1/20)))

def active (G : Table) := Exact.lt 0 (G.atValue (-2/5)) && decide (G.w G.n ≤ 1000000000)

structure Sound : Prop where
  table : F.T.Smooth F.K
  top : F.T.spline.v F.T.spline.n = 1
  pos : 0 < F.δ.real
  min : Exact.le (17/100) (F.T.atValue (-2/5))
  smooth : F.R.real.Regular

variable {F p G l γ}

theorem sound (h : F.core) : F.Sound := by
  simp only [core,Bool.and_eq_true,decide_eq_true_eq,Exact.lt_iff] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := h
  refine ⟨Table.smooth (Table.valid a) b,?_,by simpa using d,e,F.R.regular f⟩
  change Table.num (F.T.w F.T.n) = 1
  norm_num [c,Table.num]

namespace Sound
variable (h : F.Sound)

include h

lemma zero : F.zero.Good := ⟨h.table,h.top.le,by simp [Profile.zero]⟩

lemma assemble {W : Window} {Q : Approximation} (hp : p.Proper)
    (hc : hp.law.Clear) (hs : F.R.real.Smooth hp.law) (hw : W.Conditions F.R hp)
    (hv : W.check p F.R Q) (hq : Q.check F.T (-2/5) 0) (hn : F.numbers p)
    (hg : G.Smooth (Exact.natural l/1000)) (ha : active G)
    (hγ : γ.real ∈ Ioc (0:ℝ) 1) : (F.book G l p γ).Sound := by
  simp only [numbers,Bool.and_eq_true,Exact.le_iff,h.table.toValid.atValue] at hn
  simp only [active,Bool.and_eq_true,Exact.lt_iff,decide_eq_true_eq,hg.toValid.atValue] at ha
  refine ⟨hp,h.table,hg,h.top,?_,?_,hγ,h.pos,hc,
    Window.valid hw h.table.toValid hv hq h.min,hs,?_,?_,h.table.lip,h.table.inc,?_⟩
  · change (G.w G.n:ℝ)/1000000000 ≤ 1
    rw [div_le_one (by norm_num)]
    exact_mod_cast ha.2
  · refine mul_pos hγ.1 ?_
    change 0 < G.spline.val (-0.4)
    norm_num at ha ⊢; exact ha.1
  · simpa using! hn.1.1
  · change p.g.real ≤ 0.25; norm_num at hn ⊢; exact hn.1.2
  intro x hx
  have he := h.table.inc.mono (hp.law.A_anti hx.2)
  refine le_trans ?_ he
  norm_num [Law.A,Params.Proper.law] at hn ⊢
  exact hn.2

set_option maxHeartbeats 0 in
theorem registers {Q : Approximation} (hc : Primary F.R) (hq : Q.check F.T (-2/5) 0)
    (hw : broad.check first F.R Q) (hn : F.numbers first) (ha : active F.T) :
    F.beginSplit.Sound ∧ F.endSplit.Sound := by
  have hg : Plane.splitTable.Smooth (Exact.natural 2000 / 1000) :=
    Table.smooth Plane.split_table_valid (by decide +kernel)
  have hb : F.numbers second := hn
  have hd : broad.check second F.R Q := hw
  exact ⟨⟨h.assemble first_proper first_clear (first_smooth h.smooth hc) (first_window hc)
    hw hq hn hg (by decide +kernel) (by norm_num),h.zero⟩,
    ⟨h.assemble second_proper second_clear (second_smooth h.smooth hc) (second_window hc)
    hd hq hb h.table ha second_proper.tp,h.zero⟩⟩

set_option maxHeartbeats 0 in
theorem together {Q : Approximation} (hc : Secondary F.R) (hq : Q.check F.T (-2/5) 0)
    (hw : narrow.check secondary F.R Q) (hn : F.numbers secondary) : F.combined.Sound := by
  have hg : Plane.singleTable.Smooth (Exact.natural 2000 / 1000) :=
    Table.smooth Plane.single_table_valid (by decide +kernel)
  exact ⟨h.assemble secondary_proper secondary_clear (secondary_smooth h.smooth hc)
    (secondary_window hc) hw hq hn hg (by decide +kernel) (by norm_num),Plane.together_good⟩

end Sound
end Profile
end Shannon.Row

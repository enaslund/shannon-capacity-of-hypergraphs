module

public import F7.Switch

/-! # Correctness of the finite switch tests -/

@[expose] public section
namespace Shannon.Seven.Game
open Market E

def auxBlock (g : Game) (r : ℕ) :=
  if g = single then band (tailAtoms (g.aux r))
  else Table.cell (g.kind r) (g.aux r)

def auxPay (g : Game) (r : ℕ) :=
  if g = single then tailPay (g.aux r) else Table.pay (g.aux r)

def ambient (g : Game) := if g = single then pool 14 else Table.board

def block (g : Game) (b : Bool) (r : ℕ) :=
  (g.plan r).block (g.layout b) ×ˢ g.auxBlock r

def pay (g : Game) (b : Bool) (r : ℕ) :=
  (g.plan r).pay (g.layout b) * g.auxPay r

def inputs : Game → Bool → List ℕ
  | single, _ => [6,13,14]
  | pair, _ => [6,13,12,15]
  | triple, b => [13,13,if b then 13 else 12,15]

def rule (g : Game) (b : Bool) : Rule :=
  ⟨g.inputs b, total (List.range g.count) (g.pay b)⟩

variable {g : Game} {b : Bool} {i j k : ℕ} {a d c : Key}

lemma valid (h : g.good i) (b : Bool) : (g.plan i).valid (g.layout b) := by
  have t := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1
  cases g <;> exact t

lemma aux_valid (h : g.good i) :
    if g = single then g.aux i ∈ tailIds else g.aux i < 16 := by
  have t := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2
  split at t <;> simp_all only [decide_eq_true_eq, ↓reduceIte]

lemma entry (h : g.good i) (ha : a ∈ (g.plan i).expands (g.layout b)) :
    g.shape a = g.kind i ∧ (g.ranks a).atId (g.aux i) = i + 1 ∧
    ∀ f, (g.plan i).permits (g.layout b) f → (g.ranks a).admits f (g.aux i) := by
  have ha' : a ∈ (g.plan i).expands (g.layout false) := by cases g <;> exact ha
  obtain ⟨t, hf⟩ := (Bool.and_eq_true _ _).mp
    (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).2 a ha')
  obtain ⟨hu, hv⟩ := (Bool.and_eq_true _ _).mp t
  refine ⟨eq_of_beq hu, eq_of_beq hv, fun f hp => ?_⟩
  have hpf : (g.plan i).permits (g.layout false) f := by cases g <;> exact hp
  rw [Ranks.admits, eq_of_beq hf]
  exact beq_iff_eq.mpr (Plan.cover _ _ _ hpf)

lemma aux_inside (h : g.good i) : g.auxBlock i ⊆ g.ambient := by
  have ha := aux_valid h
  unfold auxBlock ambient
  split
  next he =>
    rw [ite_eq_left he] at ha
    intro w hw
    exact (band_flatMap tailIds tailAtoms).mpr ⟨_, ha, hw⟩
  next ne => rw [ite_eq_right ne] at ha; exact Table.inside ha

lemma aux_paid (h : g.good i) : Pays (g.auxPay i) (g.auxBlock i) := by
  have ha := aux_valid h
  unfold auxBlock auxPay
  split
  next he => rw [ite_eq_left he] at ha; exact tail_price ha
  · exact Table.price _ _

lemma paid (h : g.good i) : Pays (g.pay b i) (g.block b i) :=
  (Plan.paid (valid h b) (by cases g <;> rfl) (by cases g <;> rfl)).product (aux_paid h)

lemma test_of_ap {x y z : Three Word} (check : g.verified (g.layout false))
    (hx : Reads (g.layout b) a x) (hy : Reads (g.layout b) d y)
    (hz : Reads (g.layout b) c z) (h : ap x y z) : g.test a d c := by
  have ok : g.verified (g.layout b) := by cases g <;> exact check
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _
    (edge hx.1 hy.1 hz.1 h.1)) _ (edge hx.2.1 hy.2.1 hz.2.1 h.2.1)) _
    (edge hx.2.2 hy.2.2 hz.2.2 h.2.2)

lemma agree (check : g.verified (g.layout false)) (hi : g.good i) (hj : g.good j)
    (hk : g.good k) (h₁ : j ≤ i) (h₂ : j ≤ k)
    {x y z : Three Word × Word} (hx : x ∈ g.block b i) (hy : y ∈ g.block b j)
    (hz : z ∈ g.block b k) (h : ap x y z) : i = j ∧ j = k := by
  obtain ⟨a, ha, ax⟩ := Plan.read (valid hi b) hx.1
  obtain ⟨d, hd, dy⟩ := Plan.read (valid hj b) hy.1
  obtain ⟨c, hc, cz⟩ := Plan.read (valid hk b) hz.1
  obtain ⟨sa, ra, _⟩ := entry hi ha
  obtain ⟨sd, rd, p⟩ := entry hj hd
  obtain ⟨sc, rc, _⟩ := entry hk hc
  have ok := test_of_ap check ax dy cz h.1
  have hp := p _ (Plan.permitted ax hy.1 cz h.1)
  have hf : hits (g.layout b) a c = hits (g.layout false) a c := by cases g <;> rfl
  rw [hf] at hp
  have ai := aux_valid hi
  have aj := aux_valid hj
  have ak := aux_valid hk
  have xu := hx.2
  have yu := hy.2
  have zu := hz.2
  suffices (g.ranks a).atId (g.aux i) = (g.ranks d).atId (g.aux j) ∧
      (g.ranks d).atId (g.aux j) = (g.ranks c).atId (g.aux k) by omega
  by_cases e : g = single
  · simp only [test, auxBlock, ite_eq_left e] at ok xu yu zu ai aj ak
    have lt {r} (hr : r ∈ tailIds) : r < 30 := by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hr
      simp only [List.mem_range] at hn
      omega
    exact Ranks.sound ok (tail_hit ai aj ak xu yu zu h.2) (lt ai) (lt aj) (lt ak) hp
      (by omega) (by omega)
  · simp only [test, auxBlock, ite_eq_right e, tableTest_eq, sa, sd, sc] at ok xu yu zu ai aj ak
    exact Ranks.sound ok (Table.hit ai aj ak xu yu zu h.2) ai aj ak hp (by omega) (by omega)


private lemma upper (M : Market) (X : ℕ → ℝ) :
    M.price (input (g.layout b) ×ˢ g.ambient) ≤ ((g.inputs b).map (prices M X)).prod := by
  rw [M.product, input, M.product, M.product]
  cases g with
  | single =>
    change M.price (pool 6) * (M.price (pool 13) * M.price ({[]} : Set Word)) *
      M.price (pool 14) ≤ _
    rw [M.singleton]
    change _ * (_ * δ ^ 0) * _ ≤ M.price (pool 6) * (M.price (pool 13) * (M.price (pool 14) * 1))
    exact le_of_eq (by ring)
  | pair =>
    refine (mul_le_mul_of_nonneg_left (Table.upper M)
      (mul_nonneg (M.nonneg _) (mul_nonneg (M.nonneg _) (M.nonneg _)))).trans_eq ?_
    change M.price (pool 6) * (M.price (pool 13) * M.price (pool 12)) * M.price parameters =
      M.price (pool 6) * (M.price (pool 13) * (M.price (pool 12) * (M.price parameters * 1)))
    ring
  | triple =>
    refine (mul_le_mul_of_nonneg_left (Table.upper M)
      (mul_nonneg (M.nonneg _) (mul_nonneg (M.nonneg _) (M.nonneg _)))).trans_eq ?_
    rw [mul_assoc, mul_assoc]
    cases b <;> simp only [inputs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one] <;> rfl

theorem holds_of_checks (M : Market) {X : ℕ → ℝ} (hX : ∀ i, 0 < X i)
    (good : (List.range g.count).all g.good) (check : g.verified (g.layout false)) (b : Bool) :
    (g.rule b).Holds (prices M X) := by
  have ok := List.all_eq_true.mp good
  rw [Rule.Holds, rule, eval_total]
  refine le_trans (M.ordered id (g.block b) List.nodup_range ?_ ?_ ?_) (upper M X)
  · exact fun i hi _ h => ⟨Plan.inside (valid (ok _ hi) b) h.1, aux_inside (ok _ hi) h.2⟩
  · exact fun i hi => paid (b := b) (ok _ hi) M X hX
  · exact fun _ hi _ hj _ hk h₁ h₂ _ hx _ hy _ hz =>
      agree check (ok _ hi) (ok _ hj) (ok _ hk) h₁ h₂ hx hy hz

end Shannon.Seven.Game

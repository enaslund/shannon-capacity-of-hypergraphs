module

public import Shannon.AdmValTable

@[expose] public section

/-!
# Replay of signed products

Read the opcode from the low seven bits. Bit seven omits the full mask.
The remaining fields are 16-bit unsigned integers, least significant first.
References count back from the last result, starting at zero.

* Opcodes 0, 1, 2 load the corresponding signed letter at the given position.
* 3, 4, 21 load the center, even and odd classes of the shell. On the full
  shell the odd price uses an ordered gate indexed by the first field.
* Opcodes 5, 8 and 20 merge ordinary classes. Opcodes 25 and 26 can
  also use the omitted shell letter. Each side supplies its references in
  class order, with two padding fields. The first fixes the region.
  Gate indices start after these ten fields. See the trees in AdmValRules.

The last three references are packed separately in `output`.
-/

namespace Shannon.AdmVal
open Tensor Region Adm Adm.Partition

structure Plan where
  tape : List ℕ
  output : ℕ

def field (k i : ℕ) := (k >>> (16*i)) % 65536

variable {α : Type} (F : Ops α) (v : ℕ → Sign → α)

def load (j : ℕ) (i : Sign) : Entry α := ⟨⟨2^j,false⟩,false,i.val,v j i⟩

def action (a : Table α) (e : Bool) (p : ℕ → ℕ) : ℕ → Entry α
  | 0 => load v (p 0) 0
  | 1 => load v (p 0) 1
  | 2 => load v (p 0) 2
  | 3 => ⟨marked,e,0,F.six⟩
  | 4 => ⟨marked,e,1,F.ten⟩
  | 21 => ⟨marked,e,2,if e then F.ten else F.sun (p 0) F.one F.ten⟩
  | k => Table.combine F a p e (rule k)

def step (a : Table α) (k : ℕ) : Table α :=
  action F v a (k.testBit 7) (field (k >>> 8)) (k%128) :: a

def run (p : Plan) (n : ℕ) (mark : Bool) : Sign → α :=
  let t := p.tape.foldl (step F v) []
  fun j => read F (Table.get F t (field p.output j.val)) ⟨2^n-1,mark⟩ false j.val

variable {Ω : Graph} {V : Global Ω} {L : α → ℝ → Prop} {w : Assignment}
  {F v} {a : Table α}

namespace Sound

variable (g : Sound V F L) (hv : ∀ i j, L (v i j) (w i j))
include g hv

lemma load_ok (j : ℕ) (i : Sign) : Correct V L w (load v j i) :=
  ⟨_,start V (j := j) (fun k => g.nonneg (hv j k)) false i,hv j i⟩

lemma action_ok (h : Checked V L w a) (e : Bool) (p : ℕ → ℕ) (k : ℕ) :
    Correct V L w (action F v a e p k) := by
  unfold action
  split
  · exact g.load_ok hv _ _
  · exact g.load_ok hv _ _
  · exact g.load_ok hv _ _
  · exact ⟨_,initial_center V w e,g.six⟩
  · exact ⟨_,initial_even V w e,g.ten⟩
  · cases e
    · exact ⟨_,initial_full V w,g.sun _ g.one g.ten⟩
    · exact ⟨_,initial_odd V w,g.ten⟩
  · exact h.combine_ok g _ _ _

lemma tape_ok (l : List ℕ) (h : Checked V L w a) :
    Checked V L w (l.foldl (step F v) a) := by
  induction l generalizing a with
  | nil => exact h
  | cons k ks ih =>
    apply ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact g.action_ok hv h _ _ _
    · exact h x hx

/-- Each output is a lower estimate on one of three disjoint classes.
The estimates may have been constructed using different orders. -/
theorem bound (p : Plan) (n : ℕ) (m : Bool) (hp : ∀ i < n, ∃ j, 0 < w i j) :
    ∃ a b c, A V a b c ≤
        (if m then Schedule.shellCost V 6 1 10 else 1) *
        ∏ i ∈ Finset.range n, Target.signed.price V (w i) ∧
      L (run F v p n m 0) a ∧ L (run F v p n m 1) b ∧ L (run F v p n m 2) c := by
  let r : Area := ⟨2^n-1,m⟩
  have h := g.tape_ok hv p.tape (a := []) (by simp [Checked])
  have cls (j : Sign) : ∃ x, Class V w r false j.val x ∧ L (run F v p n m j) x :=
    (h.get_ok g _).read g _ _ _
  obtain ⟨a,ha,la⟩ := cls 0
  obtain ⟨b,hb,lb⟩ := cls 1
  obtain ⟨c,hc,lc⟩ := cls 2
  refine ⟨a,b,c,Class.finish ?_ ha hb hc,la,lb,lc⟩
  simpa only [r,Area.bits_all] using costs V r
    (g := fun i => Target.signed.price V (w i)) fun i hi =>
      ground_cost V Target.signed (fun j => g.nonneg (hv i j))
        (hp i (by simpa [r] using hi))

end Sound
end Shannon.AdmVal

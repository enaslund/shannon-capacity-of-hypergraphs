module

public import Shannon.AdmCompatibility
public import Shannon.AdmFourMarket

@[expose] public section

/-!
# Larger auxiliary alphabets

A quotient on the four-letter graph may use a third signed factor,
or another four-letter factor together with a signed one.
-/

namespace Shannon.Adm.Partition
open Tensor Region Linear

variable {V : Global adm} {y : ℕ → ℝ}

def tag (i : ℕ) := choices (letter i)
def branch (p : Tr Term) (i : ℕ) := scalar (incl one (vec p) (letter i))

lemma Duo.fiber {p : Tr Term} (h : Duo V y p) :
    Fiber V y (Ak 2) tag (branch p) := by
  obtain ⟨a,ha,u⟩ := h
  exact ⟨_,fun i => incl 1 (vec a) (letter i),(whole _ _ u.1 u.2).1,
    fun _ _ _ e => e,fun i => ⟨choice_cover u _,Represents.scalar (incl_ok ha _)⟩⟩

variable {ι κ : Type} {H : Weak ι} {J : Weak κ} {L : ℕ → List ι} {M : ℕ → List κ}
  {p q : ℕ → Linear}

def gridLabels (L : ℕ → List ι) (M : ℕ → List κ) (i : ℕ) :=
  (L (i/16)).flatMap fun x => (M (i%16)).map (x,·)

def gridSide (p q : ℕ → Linear) (i : ℕ) := p (i/16) * q (i%16)

lemma Fiber.cross (hy : Box y) (h : Fiber V y H L p) (g : Fiber V y J M q) :
    Fiber V y (together H J) (gridLabels L M) (gridSide p q) := by
  obtain ⟨a,u,hu,ha,f⟩ := h
  obtain ⟨b,v,hv,hb,k⟩ := g
  have hh := hu.cross hv
  rw [mul_one] at hh
  refine ⟨_,fun i => u (i/16) * v (i%16),hh,ha.cross hb,
    fun i => ⟨?_,(f _).2.times hy (k _).2⟩⟩
  refine cross_can (f _).1 (k _).1 ?_
  intro x z hx hz
  exact List.mem_flatMap.mpr ⟨_,hx,List.mem_map.mpr ⟨_,hz,rfl⟩⟩

def triLabels := gridLabels tag signedLabels
def mixedLabels := gridLabels tag evenLabels

def signedSmallCheck (t : Tree) :=
  t.quick (rectangles 3 tag) (together (Ak 2) (Ak 2))

def evenSmallCheck (t : Tree) :=
  t.quick (rectangles 4 tag) (together evenRel (Ak 2))

def tripleCheck (t : Tree) :=
  t.quick (rectangles 4 triLabels)
    (together evenRel (together (Ak 2) (together (Ak 2) (Ak 2))))

def mixedCheck (t : Tree) :=
  t.quick (rectangles 4 mixedLabels) (together evenRel (together (Ak 2) evenRel))

def doubleCheck (t : Tree) :=
  t.quick (rectangles 4 evenLabels) (together evenRel evenRel)

end Shannon.Adm.Partition

module

public import Petals.Search

/-! # The two periodic route tables and their invariant sets -/

@[expose] public section
namespace Shannon.Petals.Five
open Letter

def first (c : ℕ) : Bool :=
  [5,10,15,30,110,115,120,145,150,180].contains c

def second (c : ℕ) : Bool :=
  [5,20,25,30,40,50,55,60,75,80,85,90,180].contains c

def routesA : List (Route 3) :=
  [⟨1, 1, ![m5, p5, m5]⟩,
   ⟨0, 1, ![p5, three, m5]⟩,
   ⟨0, 1, ![three, p5, m5]⟩,
   ⟨0, 1, ![p5, m5, three]⟩,
   ⟨1, 0, ![m5, three, p5]⟩,
   ⟨1, 0, ![three, m5, p5]⟩,
   ⟨1, 0, ![m5, p5, three]⟩,
   ⟨0, 1, ![p5, p7, one]⟩,
   ⟨0, 1, ![p5, one, p7]⟩,
   ⟨0, 1, ![one, p7, p5]⟩,
   ⟨1, 0, ![one, p5, p7]⟩,
   ⟨1, 0, ![m7, one, p5]⟩,
   ⟨1, 0, ![p7, p5, one]⟩,
   ⟨0, 0, ![p5, three, three]⟩,
   ⟨0, 0, ![three, p5, three]⟩,
   ⟨0, 0, ![three, three, p5]⟩,
   ⟨2, 1, ![m5, three, three]⟩,
   ⟨2, 1, ![three, three, m5]⟩,
   ⟨2, 1, ![three, m5, three]⟩,
   ⟨1, 2, ![three, three, m5]⟩,
   ⟨1, 2, ![m5, three, three]⟩,
   ⟨1, 2, ![three, m5, three]⟩,
   ⟨0, 0, ![three, m7, one]⟩,
   ⟨0, 0, ![one, three, p7]⟩,
   ⟨0, 0, ![m7, one, three]⟩,
   ⟨0, 0, ![three, one, m7]⟩,
   ⟨0, 0, ![one, p7, three]⟩,
   ⟨0, 0, ![p7, three, one]⟩,
   ⟨2, 0, ![three, three, three]⟩,
   ⟨0, 2, ![three, three, three]⟩]

def routesB : List (Route 2) :=
  [⟨2, 2, ![p5, m8]⟩,
   ⟨2, 2, ![p8, p5]⟩,
   ⟨2, 0, ![m5, p5]⟩,
   ⟨0, 2, ![p5, m5]⟩,
   ⟨0, 2, ![two, p8]⟩,
   ⟨0, 2, ![m8, two]⟩,
   ⟨0, 0, ![p5, three]⟩,
   ⟨0, 0, ![three, p5]⟩,
   ⟨2, 1, ![m5, three]⟩,
   ⟨1, 2, ![three, m5]⟩,
   ⟨0, 0, ![m7, one]⟩,
   ⟨0, 0, ![one, m7]⟩,
   ⟨2, 1, ![one, m7]⟩,
   ⟨1, 2, ![m7, one]⟩,
   ⟨1, 0, ![three, three]⟩,
   ⟨0, 1, ![three, three]⟩]

set_option maxRecDepth 8192
set_option maxHeartbeats 200000000

theorem checkB : Search.check second first routesB := by decide +kernel

theorem checkA : Search.check first second routesA := by decide +kernel

end Shannon.Petals.Five

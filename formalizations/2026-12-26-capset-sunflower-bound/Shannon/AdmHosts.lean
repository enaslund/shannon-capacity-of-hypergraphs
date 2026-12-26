module

public import Shannon.AdmCube

@[expose] public section

/-! # Two weighted cube quotients -/
namespace Shannon.Adm.Cube

open Shannon.Adm.Cube.Tree
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def nc : Tree :=
  (node 7
    (leaf (0,0,0))
    (node 3
      (pair false 0 (node 0
          (pair false 0 (leaf (0,0,2)) (leaf (0,2,0)))
          (leaf (0,2,1))
          (leaf (0,1,2))) (leaf (2,0,0)))
      (node 1
        (pair false 0 (leaf (1,0,2)) (leaf (1,2,0)))
        (leaf (1,2,1))
        (leaf (1,1,2)))
      (pair true 2
        (leaf (2,2,2))
        (pair false 0 (leaf (2,0,1)) (leaf (2,1,0)))))
    (node 6
      (pair false 0 (leaf (0,1,0)) (pair true 4
          (leaf (2,0,2))
          (pair false 0 (leaf (0,0,1)) (leaf (1,0,0)))))
      (leaf (1,1,1))
      (node 5
        (pair false 0 (leaf (0,2,2)) (leaf (2,2,0)))
        (leaf (1,2,2))
        (leaf (2,2,1)))))

theorem nc_ok : nc.valid = true := by decide +kernel

def a83 : Tree :=
  (node 7
    (node 0
      (leaf (0,0,0))
      (leaf (0,0,1))
      (leaf (0,0,2)))
    (node 3
      (pair false 0 (leaf (0,2,0)) (leaf (2,0,0)))
      (pair true 1
        (leaf (1,2,2))
        (pair false 0 (pair false 0 (leaf (0,2,1)) (leaf (2,0,1))) (leaf (2,1,0))))
      (node 2
        (pair false 0 (pair false 0 (leaf (0,2,2)) (leaf (1,2,0))) (leaf (2,0,2)))
        (leaf (1,2,1))
        (leaf (2,1,2))))
    (pair true 6
      (node 4
        (leaf (2,2,0))
        (leaf (2,2,1))
        (leaf (2,2,2)))
      (node 5
        (pair false 0 (leaf (0,1,0)) (leaf (1,0,0)))
        (pair false 0 (leaf (0,1,1)) (leaf (1,0,1)))
        (pair false 0 (leaf (0,1,2)) (leaf (1,0,2))))))

theorem a83_ok : a83.valid = true := by decide +kernel

end Shannon.Adm.Cube

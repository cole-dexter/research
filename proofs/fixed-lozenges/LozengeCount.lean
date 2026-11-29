import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
namespace Lozenge

/-- Triangles at (x,y) have codes 2(nx+y) for up and 2(nx+y)+1 for down. -/
def neighbors (n v : ℕ) : List ℕ :=
  let p := v/2
  let x := p/n
  let y := p%n
  if v%2 = 1 then [v-1, v-1+2*n, v+1]
  else (if x+y+2 ≤ n then [v+1] else []) ++
    (if 0<x then [v+1-2*n] else []) ++ (if 0<y then [v-1] else [])

/-- Coefficients of 1/(1-t*S), through the indicated order, in descending order. -/
def reciprocalRev (s : List ℕ) : ℕ → List ℕ
  | 0 => [1]
  | d+1 =>
    let prev := reciprocalRev s d
    ((List.zipWith (·*·) s prev).sum) :: prev

/-- Z(G-v,-t)/Z(G,-t), computed by vertex deletion through finite depth. -/
def ratio (n v : ℕ) (deleted : List ℕ) : ℕ → List ℕ
  | 0 => [1]
  | d+1 =>
    let ws := (neighbors n v).filter fun w => !(deleted.contains w)
    let s := ws.foldl (fun acc w => List.zipWith (·+·) acc (ratio n w (v::deleted) d))
      (List.replicate (d+1) 0)
    (reciprocalRev s (d+1)).reverse

def down (n : ℕ) : List ℕ :=
  (List.range (n-1)).flatMap fun x => (List.range (n-1-x)).map fun y => 2*(n*x+y)+1

def powerSums (n k : ℕ) : List ℕ :=
  (down n).foldl (fun acc d => List.zipWith (·+·) acc (ratio n d [] k))
    (List.replicate (k+1) 0)

/-- Newton's identities recover matching counts from the deletion-ratio coefficients.
The input entries are indexed starting with the first power sum. -/
def matchingRev (s : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k+1 =>
    let prev := matchingRev s k
    ((List.zipWith (·*·) s prev).sum / ((k:ℤ)+1)) :: prev

def matchingCounts (n k : ℕ) : List ℤ :=
  let p := (powerSums n k).drop 1
  let s := p.zipIdx.map fun (a,i) => if i%2=0 then (a:ℤ) else -(a:ℤ)
  (matchingRev s k).reverse

end Lozenge

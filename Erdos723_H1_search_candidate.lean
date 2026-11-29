import Mathlib

/- Standalone computational candidate translated from the Python search.
   Not the official OMA.solution: the exact upstream H1 declaration was unavailable.
   The computational theorems below have not been compiled. A separate soundness
   proof connecting the enumeration to the official hypothesis is still needed.
-/
namespace Erdos723H1Search

abbrev Mask := Nat
abbrev Choice := Nat × Mask
abbrev Part := List Mask

def packedAllowed : Nat := 0xfffc3ef80fafa00f3bbfb03bed00eeaeefc0bef00bdbdcf43b5efe00e7db781eef77db7007715f55fdd75f5f003c3740d75d7ddf5d5c1dd01e7d77fa4b5ea76c0beee5fa2a83ababebbbaf00cccf3cf3f3f3f033333cf3cfcfcffc003cf3cf3f3f3ffffc0000fcfcfcfffffffff000000

def packedRequired : Nat := 0x1fedbef6efdbf6f77bf5bff76df7edf6fdf6df8fffe3fff8fffe3fff8

def packedEnds : Nat := 0x5000600220014008400880208011000a000c01040108011000a0202020401080110201020200840088005000604020404040804100220014200410081010082008400888008801040202040208011000a000c80044008401040201040108011000a400240042008201020202040108011

def lowerKey : Nat := 0x1000000000100000000080000000002000000000000000000000010000000800000000000

def upperKey : Nat := 0x1000000000400000000010000000008000000000000000000000400000000008000000000

def allowed (g : Nat) : Mask := (packedAllowed >>> (60*g)) &&& (2^60-1)
def required (g : Nat) : Mask := (packedRequired >>> (15*g)) &&& (2^15-1)
def ends (p : Nat) : Mask := (packedEnds >>> (15*p)) &&& (2^15-1)
def bit (m i : Nat) : Bool := (m &&& (2^i)) != 0
def submask (a b : Mask) : Bool := (a &&& b) == a
def smallIntersection (a b : Mask) : Bool :=
  let z := a &&& b
  (z &&& (z-1)) == 0

def topVertex (w : Mask) : Nat :=
  (List.range 15).foldl (fun a i => if bit w i then i else a) 0

-- Catalog order matches the Python recursion: largest remaining vertex first,
-- then edge indices in increasing order.
def catalog (g : Nat) : Nat → Mask → List Mask
  | 0, w => if w == 0 then [0] else []
  | fuel+1, w =>
    if w == 0 then [0] else
      let b := topVertex w
      (List.range 60).flatMap (fun p =>
        let e := ends p
        if bit (allowed g) p && bit e b && submask e w then
          (catalog g fuel (w-e)).map (fun x => 2^p+x)
        else [])

def catalogs : List (List Mask) :=
  (List.range 15).map (fun g => catalog g 6 (required g))

def catAt (g : Nat) : List Mask := catalogs[g]?.getD []

def choicesAt (opts : List Choice) (rem p : Nat) : List Choice :=
  opts.filter (fun c => bit c.2 p && submask c.2 rem)

def chooseOptions (opts : List Choice) (rem : Nat) : List Choice :=
  let points := (List.range 60).filter (fun p => bit rem p)
  let best := points.foldl (fun (acc : Option (List Choice)) p =>
    let cs := choicesAt opts rem p
    match acc with
    | none => some cs
    | some old => if cs.length < old.length then some cs else some old) none
  best.getD []

-- The first coordinate stores the key contribution for group zero.
-- Elsewhere it is zero. The second is the six-point mask.
def enumerateParts (opts : List Choice) : Nat → Mask → Nat → List (Nat × Part)
  | 0, rem, key => if rem == 0 then [(key, [])] else []
  | fuel+1, rem, key =>
    if rem == 0 then [(key, [])] else
    (chooseOptions opts rem).flatMap (fun c =>
      if key+c.1 > upperKey then [] else
        (enumerateParts opts fuel (rem-c.2) (key+c.1)).map
          (fun r => (r.1, c.2 :: r.2)))

def firstChoices : List Choice :=
  ((List.range (catAt 0).length).map (fun j =>
    (2^j, (catAt 0)[j]?.getD 0))).filter (fun c => decide (c.1 <= upperKey))

def firstParts : List (Nat × Part) := enumerateParts firstChoices 6 (allowed 0) 0

def intervalParts : List (Nat × Part) :=
  firstParts.filter (fun r => decide (lowerKey < r.1) && decide (r.1 <= upperKey))

def compatible (x y : Part) : Bool :=
  x.all (fun a => y.all (fun b => smallIntersection a b))

def domain (base : Part) (g : Nat) : List Part :=
  let opts := ((catAt g).filter (fun x => base.all (smallIntersection x))).map
    (fun x => (0,x))
  (enumerateParts opts 6 (allowed g) 0).map Prod.snd

abbrev Domains := List (Nat × List Part)

def insertDomain (x : Nat × List Part) : Domains → Domains
  | [] => [x]
  | y::ys => if x.2.length <= y.2.length then x::y::ys else y::insertDomain x ys

def sortedDomains (ds : Domains) : Domains := ds.foldr insertDomain []

def emptyDomain (ds : Domains) : Bool := ds.any (fun d => d.2.isEmpty)

def pruneFrom (g : Nat) (ds : Domains) : Domains :=
  let src := ((ds.find? (fun d => d.1 == g)).map Prod.snd).getD []
  ds.map (fun d => if d.1 == g then d else
    (d.1, d.2.filter (fun y => src.any (fun x => compatible x y))))

def sweep (ds : Domains) : Domains :=
  (sortedDomains ds).foldl (fun acc d =>
    if emptyDomain acc then acc else pruneFrom d.1 acc) ds

def eliminate : Nat → Domains → Bool
  | 0, ds => emptyDomain ds
  | fuel+1, ds =>
    if emptyDomain ds then true else eliminate fuel (sweep ds)

def checkCase (base : Part) : Bool :=
  eliminate 30 ((List.range 14).map (fun i => (i+1, domain base (i+1))))

-- Candidate kernel checks. These are untested in Lean. They concern this
-- explicit search model only, not the official H1 statement.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem catalog_counts : catalogs.all (fun c => c.length == 344) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem interval_count : firstParts.length = 124 ∧ intervalParts.length = 23 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem elimination_check : intervalParts.all (fun r => checkCase r.2) = true := by
  decide

end Erdos723H1Search

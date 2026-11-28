import Mathlib

/-!
# Collatz Research — Main.lean (Consolidated Notebook)
Lean 4 + Mathlib

This is a cumulative research notebook, not a proof of the Collatz conjecture.

IMPORTANT:
* Only declarations with actual Lean proofs below are machine-formalized here.
* Other results are recorded in the research ledger with their proof status.
* No `sorry`, `admit`, or axiom is used to pretend an open result is proved.
* The file has not been compiled in this environment; compilation must be checked
  in the user's Lean + Mathlib project.

Core map:
  ordinary Collatz: n -> n/2 (even), 3n+1 (odd)
  accelerated odd map: x -> (3x+1)/2^a, where a is the exact 2-adic valuation.
-/

namespace CollatzResearch

/-- Ordinary Collatz map on natural numbers. -/
def collatz (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Accelerated odd step with a supplied exponent. -/
def acceleratedStep (a n : Nat) : Nat :=
  (3 * n + 1) / 2 ^ a

/-- Exact valuation witness for `3*n+1`. -/
def ExactValuation (n a : Nat) : Prop :=
  2 ^ a ∣ 3 * n + 1 ∧ ¬ 2 ^ (a + 1) ∣ 3 * n + 1

/-- Prefix sum of a valuation sequence. -/
def prefixSum (a : Nat → Nat) (k : Nat) : Nat :=
  ∑ i in Finset.range k, a i

/-- Correction term in the affine iterate identity. -/
def prefixCoeff (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => 3 * prefixCoeff a k + 2 ^ prefixSum a k

theorem prefixSum_succ (a : Nat → Nat) (k : Nat) :
    prefixSum a (k + 1) = prefixSum a k + a k := by
  simp [prefixSum, Finset.sum_range_succ]

/--
Affine iteration identity.
If `2^(a_i) * x_(i+1) = 3*x_i+1`, then
`2^(A_k) * x_k = 3^k*x_0 + C_k`.
-/
theorem affine_iterate
    (a x : Nat → Nat)
    (hstep : ∀ i, 2 ^ (a i) * x (i + 1) = 3 * x i + 1) :
    ∀ k, 2 ^ prefixSum a k * x k = 3 ^ k * x 0 + prefixCoeff a k := by
  intro k
  induction k with
  | zero =>
      simp [prefixSum, prefixCoeff]
  | succ k ih =>
      rw [prefixSum_succ, pow_add]
      calc
        2 ^ prefixSum a k * 2 ^ a k * x (k + 1)
            = 2 ^ prefixSum a k * (2 ^ a k * x (k + 1)) := by ring
        _ = 2 ^ prefixSum a k * (3 * x k + 1) := by rw [hstep k]
        _ = 3 * (2 ^ prefixSum a k * x k) + 2 ^ prefixSum a k := by ring
        _ = 3 * (3 ^ k * x 0 + prefixCoeff a k) + 2 ^ prefixSum a k := by rw [ih]
        _ = 3 ^ (k + 1) * x 0 + prefixCoeff a (k + 1) := by
              simp [prefixCoeff, pow_succ]
              ring

/-- Apply a finite word of supplied valuation exponents. -/
def runWord : List Nat → Nat → Nat
  | [], n => n
  | a :: rest, n => runWord rest (acceleratedStep a n)

/-- Exact finite block computation: the listed word sends 165 to 167. -/
theorem block_165_to_167 :
    runWord [4, 1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 2, 1, 1, 1, 2, 3] 165 = 167 := by
  norm_num [runWord, acceleratedStep]

theorem first_step_165 : acceleratedStep 4 165 = 31 := by
  norm_num [acceleratedStep]

/-- First-descent property for odd positive starting values, using exact valuations. -/
def FirstDescentProperty : Prop :=
  ∀ n : Nat, n % 2 = 1 → n > 1 →
    ∃ k : Nat, k > 0 ∧
      ∃ x : Nat → Nat,
        x 0 = n ∧
        (∀ i, ∃ a : Nat, ExactValuation (x i) a ∧
          x (i + 1) = acceleratedStep a (x i)) ∧
        x k < n

/-- Shortcut Collatz map on natural numbers (odd branch includes division by 2). -/
def shortcut (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Iterate the shortcut map. -/
def shortcutIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => shortcut (shortcutIter k n)

/-- The Mersenne-family exact trajectory is recorded as a proposition for future
formalization. The corresponding mathematical induction is in the research ledger. -/
def MersenneTrajectoryFormula : Prop :=
  ∀ L j : Nat, j ≤ L →
    shortcutIter j (2 ^ L - 1) = 3 ^ j * 2 ^ (L - j) - 1

/-- A negative-cycle shadow statement is kept as a target predicate, not an axiom. -/
def ArbitrarilyLongFirstDescentDelay : Prop :=
  ∀ B : Nat, ∃ n : Nat, n > 1 ∧
    ∀ j : Nat, j ≤ B → shortcutIter j n ≥ n

end CollatzResearch

/-!
# MASTER RESEARCH LEDGER — 28 November 2026

The list below separates mathematical results from computational checks and
from open conjectures. "Proven on paper" does NOT mean Lean-formalized.

## I. Core structural results (proven on paper)

R1. Local descent, odd n ≡ 1 (mod 4):
    S(n) = (3n+1)/2^a ≤ (3n+1)/4 < n for n>1.

R2. Two-step descent, odd n ≡ 3 (mod 16):
    First accelerated step is 24q+5 for n=16q+3.
    The next step is at most 9q+2 < 16q+3.
    (The exact second valuation may exceed 3; the inequality is sufficient.)

R3. Three-step descent, odd n ≡ 11 (mod 32):
    This residue class was derived in the earlier modular analysis.
    It should be independently formalized before being used in a global cover.

R4. Exact affine iteration identity:
    2^(A_k) x_k = 3^k x_0 + C_k,
    A_k = sum_{i<k} a_i,
    C_0=0, C_(k+1)=3*C_k+2^(A_k).
    Lean theorem `affine_iterate` formalizes this recurrence form.

R5. Finite valuation-word residue theorem:
    A prescribed finite positive valuation word (a_0,...,a_(k-1))
    determines exactly one odd residue class modulo 2^(A_k+1).
    Proof: recursively lift the residue; multiplication by 3 is invertible
    modulo powers of 2. This is not yet formalized in Lean here.

R6. Finite-memory 3-adic congruence:
    For m≥1,
      x_k ≡ sum_{r=1}^m 3^(r-1) *
        2^(-(a_(k-1)+...+a_(k-r)))  (mod 3^m),
    whenever k≥m. The inverse powers are interpreted modulo 3^m.
    Thus the last m valuations determine x_k modulo 3^m.
    Not formalized in Lean here.

R7. Non-descent valuation budget:
    If x_i≥n for all i, then
      A_k ≤ k log_2(3+1/n).
    Follows from the exact product identity. Real-analysis formalization
    not included.

R8. Infinite valuation uniqueness:
    If two positive odd integers have identical infinite accelerated
    valuation sequences, then they are equal. Their difference is divisible
    by 2^(A_k+1) for every k, and A_k≥k.

R9. Eventually periodic valuations imply an actual cycle:
    A periodic tail gives two positive odd iterates with identical infinite
    future valuation sequences; R8 forces those iterates to be equal.

R10. Cycle Diophantine equation:
     For a cycle of p odd accelerated iterates,
       (2^A-3^p)x_0 = C_p,
       C_p = sum_{j=0}^{p-1} 3^(p-1-j) 2^(A_j).
     In particular 2^A>3^p.

R11. No uniform constant first-descent bound:
     For shortcut Collatz T and n=2^L-1,
       T^j(n)=3^j*2^(L-j)-1 for 0≤j≤L.
     Hence T^j(n)>n for 1≤j≤L. Therefore no single constant B
     bounds first-descent time for all starting values.

R12. Negative-cycle expansion:
     Any negative integer cycle of the shortcut map has affine form
       T^p(x)=lambda*x+beta, beta>0.
     Since its cycle point q<0 satisfies q=lambda*q+beta,
       lambda>1.

R13. Negative-cycle positive-shadow construction:
     Rotate a negative cycle to a phase where every prefix multiplier
     mu_j≥1 (choose a minimum prefix of cumulative log multipliers).
     Equality phases have q_j>q_0. For sufficiently large L, positive
     integers n=q_0+r*2^L shadow that negative cycle for L shortcut
     steps and satisfy T^j(n)>n throughout that window.
     This is the general theorem derived in Experiment 041.
     It is not yet formalized in Lean here.

R14. Exceptional-set density estimate:
     Valuation-word counting plus geometric large deviations gives a
     zero-density set of possible non-descending starting values; the
     limiting exponent reconstructed in this notebook is approximately
     0.94995553. This is related to the classical Lagarias estimate.
     It is a sparsity theorem, not an emptiness theorem, and is not
     formalized in Lean here.

## II. Published results / literature connections, not new discoveries

L1. The entropy exponent approximately 0.94995553 is associated with
    classical work of Lagarias. Our derivation is a reconstruction, not a
    claim of priority.

L2. Tao's 2022 result establishes strong descent for logarithmic-density-one
    starting values, not every positive integer.

L3. Hercher's local-minimum lower bound for hypothetical nontrivial cycles
    and large computational cycle exclusions are published results.

## III. Finite computations (not universal lemmas)

C1. The valuation block for 165 has endpoint 167 after 17 accelerated
    steps, but its first accelerated step is 165 -> 31. It is NOT a
    non-descending orbit and NOT a counterexample.

C2. Earlier period-3 through period-16 cycle enumerations were reported.
    Do not treat their complete range as independently verified unless
    the exact enumerator and output are rerun.

C3. Residue-tree DP tables from earlier messages are not accepted as
    verified until the recurrence, terminal states, and implementation
    are independently audited.

## IV. Withdrawn / corrected claims

W1. A fixed contracting valuation word cannot be claimed to occur only
    finitely often in a non-descending orbit. The earlier argument
    confused local decrease with descent below the original start.

W2. The −17 shortcut cycle has period 11, not 18. The number 18 referred
    to a different counting convention and was incorrectly labelled.

W3. A finite modular compatibility argument alone does not eliminate an
    infinite positive integer orbit.

W4. A finite residue-class representative descending does not imply every
    member of its residue class descends without a uniform class proof.

R15. Valuation overshoot distribution (derived on paper; Lean formalization and
    literature-priority audit pending): Let a_i be the exact positive 2-adic
    valuations along the accelerated odd orbit, A_k=sum_{i<k} a_i, and let
    tau be the first k with A_k >= h. For a fixed h>=1, define D=A_tau-h.
    Counting finite valuation words by their unique odd residue classes gives
      density(D=d) = 2^(-(d+1)) for every d>=0.
    Proof outline: if the cumulative valuation before the crossing is b<h,
    there are 1 possible empty prefixes for b=0 and 2^(b-1) positive
    compositions for b>=1. Summing gives 2^(h-1) words for each d. Each
    word has total valuation h+d and occupies one odd residue class modulo
    2^(h+d+1), among 2^(h+d) odd classes. This is a finite-modulus density
    statement; it does NOT prove Collatz descent. It is not yet a Lean theorem.

## V. Open problems

O1. Prove FirstDescentProperty for every odd n>1.
O2. Eliminate all nontrivial positive Collatz cycles.
O3. Eliminate unbounded, non-eventually-periodic positive orbits.
O4. Formalize the finite valuation-word residue theorem in Lean.
O5. Formalize the negative-cycle shadow theorem in Lean.
O6. Compile this file in the user's Lean + Mathlib project and fix any
    version-specific elaboration issues.
O7. Formalize R15 (valuation overshoot distribution) in Lean and check its
    precise density interpretation against the literature.

The full Collatz conjecture remains open.
-/

/-!
# Latest experiment note — Experiment 034

The valuation-overshoot calculation R15 is a paper derivation only. No Lean
constant is declared for it, so it cannot be mistaken for a machine-checked
theorem. The next target is to combine first-passage valuation information
with the exact multiplicative identity

  x_k / x_0 = (3^k / 2^(A_k)) * product_{i<k}(1 + 1/(3*x_i))

and obtain an unconditional first-descent theorem.
-/

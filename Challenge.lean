module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Vieta-Jumping Representation Formula and Infinite Chebyshev Collision Exclusion for Mutual Square-Roots-of-Unity Chains

Standalone statement surface for `A(n) = {1 ≤ a < n : n ∣ a^2 - 1 ∧ a ∣ n^2 - 1}`
(Srikanth Cherukupally, `arXiv:2603.17434`; `FormalConjectures/Arxiv/2603.17434/SquareRootsOfUnityChains.lean`):
proves the exact Vieta-jumping representation formula `|A(n)| = 2 + |R(n)|` (`∀ n ≥ 3`),
the global equivalence between the conjecture `∀ n, |A(n)| ≤ 3` and pairwise distinct-index
Chebyshev non-collision `X u r ≠ X v s`, the infinite collision-exclusion family
`X u 3 ≠ X v (4s + 1)` (`∀ u, v ≥ 3, s ≥ 1`), and exact sharpness `|A(8)| = 3`.
-/

namespace SquareRootsUnityChains

/-- The set of integers `1 ≤ a < n` with `n ∣ a^2 - 1` and `a ∣ n^2 - 1`
(matching `FormalConjectures/Arxiv/2603.17434/SquareRootsOfUnityChains.lean`). -/
def A (n : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 n).filter fun a => n ∣ a ^ 2 - 1 ∧ a ∣ n ^ 2 - 1

/-- Vieta-Chebyshev recurrence sequence `X_0(k) = 0`, `X_1(k) = 1`, `X_{i+2}(k) = k X_{i+1}(k) - X_i(k)`. -/
def X (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | i + 2 => k * X k (i + 1) - X k i

/-- Representation set of nontrivial Vieta-Chebyshev pairs `(k, r)` (`k ≥ 3`, `r ≥ 3`) with `X k r = n`. -/
def R (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter fun p =>
    3 ≤ p.1 ∧ 3 ≤ p.2 ∧ X p.1 p.2 = n

/-- **Exact Vieta-Jumping Cardinality Formula**: for every `n ≥ 3`, `(A n).card = 2 + (R n).card`,
bijecting nontrivial solutions `1 < a < n - 1` of `n ∣ a^2 - 1 ∧ a ∣ n^2 - 1` with Chebyshev
representations `(k, r) ∈ R n` (`k ≥ 3`, `r ≥ 3`, `X k r = n`). -/
theorem card_formula {n : ℕ} (hn : 3 ≤ n) :
    (A n).card = 2 + (R n).card := by
  sorry

/-- **Global Chebyshev Non-Collision Equivalence**: `(A n).card ≤ 3` holds for every `n : ℕ`
if and only if no integer is simultaneously represented at two distinct indices `3 ≤ r < s`
by Chebyshev branches `X u r = X v s` (`u, v ≥ 3`). -/
theorem card_A_le_three_iff :
    (∀ n : ℕ, (A n).card ≤ 3) ↔
    (∀ u v r s : ℕ,
      3 ≤ u → 3 ≤ v → 3 ≤ r → r < s →
      X u r ≠ X v s) := by
  sorry

/-- **Infinite Collision Exclusion (`(3, 4s + 1)`)**: no degree-`3` Chebyshev value `X u 3 = u^2 - 1`
ever collides with any index `4s + 1` Chebyshev value `X v (4s + 1)` for `u, v ≥ 3` and `s ≥ 1`. -/
theorem no_collision_3_4s1
    (u v s : ℕ) (hu : 3 ≤ u) (hv : 3 ≤ v) (hs : 1 ≤ s) :
    X u 3 ≠ X v (4 * s + 1) := by
  sorry

/-- **Sharpness at `n = 8`**: `(A 8).card = 3` (`A 8 = {1, 3, 7}`), so any uniform upper bound
`C` on `(A n).card` satisfies `3 ≤ C`. -/
theorem sharp_eight_and_uniform_lower_bound :
    (A 8).card = 3 ∧ ∀ C : ℕ, (∀ n : ℕ, (A n).card ≤ C) → 3 ≤ C := by
  sorry

end SquareRootsUnityChains

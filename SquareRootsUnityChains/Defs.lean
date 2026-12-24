module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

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

end SquareRootsUnityChains

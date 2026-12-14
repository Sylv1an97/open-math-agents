import Mathlib

/-!
# Interchanging the two sums in the explicit formula for π₀(x)

Source: https://mathoverflow.net/questions/419790
Credit: @Sylv1an97

The final question in the edit concerns the Möbius sum and the sum over
all zeta zeros. Both iterated sums must converge, with the same value.
-/

namespace OMA.S_mo_419790

open Filter

-- Ei away from zero. The real axis uses the real principal value.
-- Off that axis conjugate arguments use conjugate logarithms.
noncomputable def expIntegral (z : ℂ) : ℂ :=
  (Real.eulerMascheroniConstant : ℂ) +
    (if z.im = 0 then (Real.log |z.re| : ℂ) else Complex.log z) +
    ∑' k : ℕ, z ^ (k + 1) / ((k + 1 : ℂ) * (Nat.factorial (k + 1) : ℂ))

noncomputable def summand (x : ℝ) (n : ℕ) (ρ : ℂ) : ℂ :=
  (ArithmeticFunction.moebius n : ℂ) / n *
    expIntegral (ρ * (Real.log x : ℂ) / n)

-- Ordinary partial sums starting with index 1, without absolute convergence.
def orderedSum (f : ℕ → ℂ) (s : ℂ) : Prop :=
  Tendsto (fun n : ℕ => ∑ j ∈ Finset.Icc 1 n, f j) atTop (nhds s)

-- A bounded height in the critical strip gives a finite set of zeros.
-- The two members of each conjugate pair enter at the same height.
noncomputable def atHeight (f : ℂ → ℂ) (T : ℝ) : ℂ :=
  ∑ᶠ ρ ∈ {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T},
    (analyticOrderNatAt riemannZeta ρ : ℂ) * f ρ

-- The trivial zeros -2, -4, ... contribute separately.
def zeroSum (f : ℂ → ℂ) (s : ℂ) : Prop :=
  ∃ a b : ℂ, orderedSum (fun k => f (-2 * (k : ℂ))) a ∧
    Tendsto (atHeight f) atTop (nhds b) ∧ s = a + b

theorem main : ∀ x : ℝ, 1 < x →
    ∃ (s : ℂ) (rows : ℕ → ℂ) (cols : ℂ → ℂ),
      (∀ n : ℕ, 1 ≤ n → zeroSum (summand x n) (rows n)) ∧
      orderedSum rows s ∧
      (∀ ρ : ℂ, riemannZeta ρ = 0 →
        orderedSum (fun n => summand x n ρ) (cols ρ)) ∧
      zeroSum cols s := by
  sorry

end OMA.S_mo_419790

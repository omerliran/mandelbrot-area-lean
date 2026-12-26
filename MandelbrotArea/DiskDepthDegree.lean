module

public import MandelbrotArea.DiskDepthBasic

/-!
# Degree bounds on a disk over a bounded number of periods
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x a : ℂ} {P : ℂ ≃ₜ ℂ} {U : Set ℂ} {m h j k q : ℕ}
  {ψ φ : ℂ → ℂ} {s : ℝ} {G : ℕ → ℂ → ℂ} {D : ℂ → Set ℂ}

public theorem PullCount.bound (u : PullCount m x P h D j) (c : Cycles m x P)
    (p : j ≤ q*(m+1)) (v : a ∈ markSet m x P h) (f : U.Finite) :
    (D a ∩ ((quad x)^[j] ⁻¹' U)).Finite ∧
    (D a ∩ ((quad x)^[j] ⁻¹' U)).ncard ≤ 2^q * U.ncard := by
  obtain ⟨fin, b⟩ := u a v U f
  exact ⟨fin, b.trans (Nat.mul_le_mul_right U.ncard
    (Nat.pow_le_pow_right (by decide) (criticalTimes_bound c a p)))⟩

public theorem Layered.fiber (d : Layered m x P ψ φ s G k h D)
    (c : Cycles m x P) (p : h ≤ 8*(m+1)) (v : a ∈ markSet m x P h)
    (r : j ≤ h) (y : ℂ) :
    (D a ∩ ((quad x)^[j] ⁻¹' {y})).Finite ∧
    (D a ∩ ((quad x)^[j] ⁻¹' {y})).ncard ≤ 256 := by
  simpa only [ncard_singleton, mul_one, show (2:ℕ)^8 = 256 by decide] using
    (d.count j r).bound c (r.trans p) v (finite_singleton y)

end MandelbrotArea.Periods.Renorm.Coverage.Surface

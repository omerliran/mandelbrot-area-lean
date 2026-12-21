module

public import MandelbrotArea.SurgeryFourierRecurrence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A uniform bound in sum and decay on individual classes
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {M : ℝ} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


namespace Spectrum
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

/-- Each individual affine test must become small, uniformly in its coefficients. -/
public theorem diffuse (s : InfiniteReturns c) (h : ¬Coherent c) (b : 0 < ε) :
    ∃ L > 0, ∀ q ≥ L, ∀ U V, Level c q U V → ∀ t : ℂ, IsPrimitiveRoot t q →
      ∀ j < q, ∀ z w : ℂ, (∀ i : ℕ, i%q=j → ‖z+w*critical i c‖ ≤ 1) →
      ‖z*profile c t q j+w*location c t q j‖ ≤ ε := by
  obtain ⟨δ,e,N,S,a⟩ := witness s (fun y ↦ h (Intervals.single s y))
  obtain ⟨L,l,G⟩ := Surgery.RootFloor.Diffuse.residue s (mul_pos b e)
  refine ⟨L,l,?_⟩
  intro q f U V v t p j y z w B
  apply le_of_tendsto (((coefficient s e a v p y).const_mul z).add
    ((located s e a v p y).const_mul w)).norm
  filter_upwards [a.late.eventually G] with n g
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,norm_div,
    div_le_iff₀ (norm_pos_iff.mpr (nonzero e a n))]
  refine (affine_norm (a.separate n) B).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (a.big n).le b.le))
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt y,mul_assoc] using g q f j

public theorem disk_bound (s : InfiniteReturns c) (h : ¬Coherent c) :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} {U V : Set ℂ} {t : ℂ},
      Level c q U V → IsPrimitiveRoot t q → ∀ (z : ℕ → ℂ) (r : ℕ → ℝ),
      (∀ j, 0 < r j) → (∀ i, ‖critical i c - z (i%q)‖ ≤ r (i%q)) →
      diskCost c t q z r ≤ K := by
  obtain ⟨δ,e,N,S,a⟩ := witness s (fun y ↦ h (Intervals.single s y))
  exact ⟨1/δ,by positivity,fun v p z _ u f ↦ disks s e a v p z u f⟩
end Spectrum
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility

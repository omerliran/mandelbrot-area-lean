module

public import MandelbrotArea.SurgeryTurnUniform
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
# Every weight pays into a bounded stretch of the angular loss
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


open Spectrum
open Obstruction.Sliding
open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
namespace TurningGap
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

@[expose] public def charge (c : ℂ) (u : ℕ → ℂ) (i : ℕ) :=
  ‖dyn c (i+1)‖⁻¹ * loss (critical i c * conj (u i))

@[expose] public def spent (c : ℂ) (u : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, charge c u i

public lemma charge_nonneg (c : ℂ) (u : ℕ → ℂ) (i : ℕ) : 0 ≤ charge c u i :=
  mul_nonneg (by positivity) (loss_nonneg _)

public lemma propagate (s : InfiniteReturns c) (i j : ℕ) :
    ‖dyn c i‖⁻¹ ≤ 4^j * ‖dyn c (i+j)‖⁻¹ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have y := backward s (i+j+1)
    rw [Intervals.endpoint,Intervals.endpoint] at y
    rw [← add_assoc,pow_succ,mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left y (by positivity))

public lemma charge_one (s : InfiniteReturns c) (g : 0 < q) :
    ∃ m : ℕ, ∃ ε > (0:ℝ), ∀ u, Pattern q u → ∀ i, ∃ j < m,
      ε * ‖dyn c i‖⁻¹ ≤ charge c u (i+j) := by
  obtain ⟨m,r,d,h⟩ := uniform_loss s g
  refine ⟨m,r/4^m,by positivity,fun u b i ↦ ?_⟩
  obtain ⟨j,l,y⟩ := h _ (critical_in_orbit c i) _ (shifted_pattern b i)
  have e : point c (critical i c) j = critical (i+j) c := by
    rw [critical_eq,critical_eq,add_comm,iterate_add_apply]
    rfl
  rw [e] at y
  refine ⟨j,l,?_⟩
  have w := (propagate s i (j+1)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
      (Nat.succ_le_iff.mpr l)) (by positivity))
  rw [← add_assoc] at w
  rw [charge,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (loss _)]
  exact (mul_le_mul_of_nonneg_left w d.le).trans (by
    rw [mul_comm ((4:ℝ)^m),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right y (by positivity))
      (by positivity))
end TurningGap
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility

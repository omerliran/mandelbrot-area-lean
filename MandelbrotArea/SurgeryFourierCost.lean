module

public import MandelbrotArea.SurgeryFourierNormalize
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
# Total variation of the inverse Fourier profiles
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

public lemma part_norm (c : ℂ) (h : Separate (n+1) F) (q j : ℕ) :
    ‖part (fun i ↦ mask c F i * (dyn c i)⁻¹) n q j‖ ≤
      ∑ i ∈ Finset.range (n+1) with i%q=j, ‖dyn c i‖⁻¹ := by
  unfold part
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [norm_mul,norm_inv]
  exact mul_le_of_le_one_left (by positivity) (mask_le c h i)

public theorem cost (s : InfiniteReturns c) (e : 0 < δ) (a : Witness c δ N S)
    (v : Level c q U V) (p : IsPrimitiveRoot t q) : variation c t q ≤ 1/δ := by
  apply le_of_tendsto (tendsto_finsetSum (Finset.range q)
    fun j m ↦ (coefficient s e a v p (Finset.mem_range.mp m)).norm)
  filter_upwards with n
  simp only [norm_div,← Finset.sum_div]
  rw [div_le_div_iff₀ (norm_pos_iff.mpr (nonzero e a n)) e,one_mul,mul_comm]
  apply le_trans _ (a.big n).le
  apply mul_le_mul_of_nonneg_left _ e.le
  exact (Finset.sum_le_sum fun j _ ↦ part_norm c (a.separate n) q j).trans_eq
    (group v.pos (fun i ↦ ‖dyn c i‖⁻¹))

/-- Failure to approximate the derivative imposes a bound on
the full variation, uniformly in the tower period. -/
public theorem bounded (s : InfiniteReturns c) (h : ¬Coherent c) :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} {U V : Set ℂ} {t : ℂ},
      Level c q U V → IsPrimitiveRoot t q → variation c t q ≤ K := by
  obtain ⟨δ,e,N,S,w⟩ := witness s (fun y ↦ h (Intervals.single s y))
  exact ⟨1/δ,by positivity,fun v b ↦ cost s e w v b⟩
end Spectrum
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility

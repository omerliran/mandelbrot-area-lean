module

public import MandelbrotArea.SurgerySharpExist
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
# Asymptotic optimality of the regular interval families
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
namespace Sharp
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

public theorem level_bound (s : InfiniteReturns c) (p : Separate (n+1) F)
    (a : ℕ → ℂ) (b : ∀ i, ‖a i‖ ≤ B) :
    ‖shifted c F 0‖ ≤ defect c a n + B * ∑ l ∈ F, ends c l := by
  have v := (Intervals.lower p (gain c B)).trans
    (Intervals.necessary s (Y₀:=a) (n:=n) (fun i _ ↦ b i))
  simp_rw [gain_eq] at v
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← shifted_abs] at v
  exact sub_le_iff_le_add.mp v

@[expose] public def ratio (c : ℂ) (N : ℕ → ℕ) (S : ℕ → Finset (ℕ × ℕ)) (i : ℕ) :=
  ‖shifted c (S i) 0‖ / Renorm.weights c (N i)

public theorem ceiling (s : InfiniteReturns c) (h : Witness c δ N S)
    (e : optimalCost c < R) : ∀ᶠ i in atTop, ratio c N S i < R := by
  obtain ⟨r,y,u⟩ := exists_between e
  obtain ⟨a,⟨B,_,b⟩,g⟩ := arbitrarily_close y
  have z := h.small.const_mul B
  rw [mul_zero] at z
  filter_upwards [z.eventually (gt_mem_nhds (sub_pos.mpr u))] with i m
  rw [← mul_div_assoc,div_lt_iff₀ (weights_pos c (N i))] at m
  rw [ratio,div_lt_iff₀ (weights_pos c (N i))]
  linarith only [level_bound s (h.separate i) a b,m,g (N i)]

public theorem sharp (s : InfiniteReturns c) (h : Tight c N S) :
    Tendsto (ratio c N S) atTop (𝓝 (optimalCost c)) := by
  refine tendsto_order.mpr ⟨fun R e ↦ ?_,fun _ ↦ ceiling s h.base⟩
  filter_upwards [(target_limit c).eventually (lt_mem_nhds e)] with i g
  exact g.trans ((lt_div_iff₀ (weights_pos c (N i))).mpr (h.large i))
end Sharp
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility

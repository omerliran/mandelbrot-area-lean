module

public import MandelbrotArea.SurgeryFourierPosition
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
# Exact limiting first moment at each root of unity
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

public lemma negligible (e : 0 < δ) (a : Witness c δ N S) {D : ℕ → ℂ} (r : ℝ)
    (u : ∀ n, ‖D n‖ ≤ r*∑ l ∈ S n, ends c l) :
    Tendsto (fun n ↦ D n / shifted c (S n) 0) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε g
  have B := a.small.const_mul r
  rw [mul_zero] at B
  filter_upwards [B.eventually (gt_mem_nhds (mul_pos g e))] with n m
  rw [← mul_div_assoc,div_lt_iff₀ (weights_pos c (N n)),mul_assoc] at m
  rw [dist_zero_right,norm_div,div_lt_iff₀ (norm_pos_iff.mpr (nonzero e a n))]
  exact (u n).trans_lt (m.trans (mul_lt_mul_of_pos_left (a.big n) g))

public lemma off_two (b : ‖t‖ = 1) : 2-t ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h] at b
  norm_num at b

public theorem position_limit (s : InfiniteReturns c) (e : 0 < δ) (a : Witness c δ N S)
    (v : Level c q U V) (b : ‖t‖ = 1) (h : t^q = 1) :
    Tendsto (fun n ↦ position c t (S n) / shifted c (S n) 0)
      atTop (𝓝 (2*c*response c t/(2-t))) := by
  have u := negligible e a (D:=fun n ↦ (2-t)*position c t (S n) - 2*c*sample c t (S n))
    2 (fun _ ↦ position_bound s b _)
  have w := ((u.add ((normalized s e a v b h).const_mul (2*c))).div_const (2-t))
  rw [zero_add] at w
  refine w.congr' (Eventually.of_forall fun n ↦ ?_)
  have x := nonzero e a n
  have y := off_two b
  field_simp
  ring
end Spectrum
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility

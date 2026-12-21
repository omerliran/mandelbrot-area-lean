module

public import MandelbrotArea.CubicGuardOften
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

/-!
# Uniformly bounded high moments on a common sequence of returns
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Shield

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}
  {α β w κ η B₀ : ℝ} {U : Set ℂ}

open Trimmed


open QuadTransfer.Bands.Test

public structure Regular (c : ℂ) (B L A δ ω : ℝ) (k : ℕ) : Prop where
  shield : Gap.Shielded c k B
  lower : δ ≤ ‖dyn c (k+1)‖
  upper : ‖dyn c (k+1)‖ ≤ L
  slope : Surgery.VariableDisk.Slope c k A ω

public theorem frequent (s : InfiniteReturns c)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K ∧ cost c q n ≤ t) :
    ∃ B L A δ : ℝ, 1 ≤ B ∧ 2048 ≤ L ∧ 1 ≤ A ∧ 0 < δ ∧
    ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop, ‖critical k c‖ < ε ∧
      Regular c B L A δ (((q+1:ℕ):ℝ)*OrbitPower.exponent) k := by
  obtain ⟨C,d⟩ := Carve.budget
  let M := max K (65536*limit C)
  obtain ⟨B,L,A,δ,y,u,g,o,F⟩ := shielded d
    (show 65536*limit C ≤ M from le_max_right ..) (q+1)
  refine ⟨B,L,A,δ,y,u,g,o,fun ε p ↦ frequently_atTop.mpr ?_⟩
  intro N
  obtain ⟨r,a,b,Y⟩ := avoid_finite s p (Finset.range N)
  obtain ⟨n,Z,t₀⟩ := records s h (show K ≤ M from le_max_left ..)
    (show 0 < r/2048 by positivity)
  obtain ⟨i,_,z,_,v,w,H,D⟩ := F s Z
  have r₀ : ‖critical i c‖ < r := by linarith only [t₀,z]
  exact ⟨i,le_of_not_gt fun f ↦ r₀.asymm (Y i (Finset.mem_range.mpr f)),
    r₀.trans_le b,H,v,w,D⟩

public theorem moments (s : InfiniteReturns c) (y : Timely c) :
    ∃ B L A δ ω : ℝ, 1 ≤ B ∧ 2048 ≤ L ∧ 1 ≤ A ∧ 0 < δ ∧ 0 ≤ ω ∧
      (∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop,
        ‖critical k c‖ < ε ∧ Regular c B L A δ ω k) ∧
      ∀ m : ℕ, 4+3*ω < (m:ℝ) → ∃ C : ℝ, 0 < C ∧
        ∀ k : ℕ, Regular c B L A δ ω k → High.energy c k m ≤ C := by
  obtain ⟨q,K,t,_,h⟩ := y
  obtain ⟨B,L,A,δ,b,u,a,e,F⟩ := frequent s h
  have w := mul_nonneg (Nat.cast_nonneg (q+1)) OrbitPower.exponent_pos.le
  refine ⟨B,L,A,δ,_,b,u,a,e,w,F,?_⟩
  intro m t₀
  obtain ⟨C,p,G⟩ := Surgery.TerminalPacking.shielded_energy b e a w t₀
  exact ⟨C,p,fun k z ↦ G s z.shield z.lower z.slope⟩
end Shield

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic

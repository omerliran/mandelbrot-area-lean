module

public import MandelbrotArea.SurgeryAttachmentPotential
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
# A uniform lower bound across all levels and all angles
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Attachment

open RadialSum RadialSum.TracePair.Chebyshev

variable {c t x y z w : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ}


public lemma twisted_le (c : ℂ) (b : ‖t‖ = 1) (n : ℕ) :
    ‖twisted c t (n+1)‖ ≤ Renorm.weights c n := by
  rw [twisted,Renorm.weights]
  refine (norm_sum_le _ _).trans_eq ?_
  simp [weightedTerm,norm_pow,b]

public theorem capped (s : InfiniteReturns c) (a : carry c δ)
    (v : Level c q U V) (b : ‖t‖ = 1) (h : t^q = 1) :
    ‖response c t‖ * δ ≤ 1 := by
  by_contra! e
  have g := (rotation s v b h).norm.eventually_lt_const
    (show ‖(0:ℂ)‖ < ‖response c t‖ * δ - 1 by rw [norm_zero]; linarith)
  obtain ⟨n,u,l⟩ := (Frequently.and_eventually a g).exists
  have r := weights_pos c n
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg r.le,div_lt_iff₀ r,
    norm_sub_rev] at l
  have H := norm_le_norm_sub_add (response c t * partialSum c (n+1)) (twisted c t (n+1))
  rw [norm_mul] at H
  linarith only [H,l,twisted_le c b n,mul_le_mul_of_nonneg_left u.le (norm_nonneg (response c t))]

public theorem potential_floor (s : InfiniteReturns c) (d : 0 < δ) (a : carry c δ)
    (v : Level c q U V) (b : ‖t‖ = 1) (h : t^q = 1) :
    Real.log δ ≤ potential c t := by
  have u := capped s a v b h
  rw [response_value s v b h,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one] at u
  exact (Real.log_le_iff_le_exp d).mpr u
end Phase.Attachment

end
end MandelbrotArea.Periods.Susceptibility

module

public import MandelbrotArea.SurgeryAttachmentReorder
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
# Real logarithms of distances at rational multiplier angles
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


@[expose] public def gap (c : ℂ) (D : ↑components) (w : ℂ) :=
  Real.log ‖c-Arc.extended D w‖ - Real.log ‖c-Arc.extended D 1‖

public lemma gap_value (h : Repelling c) (p : ℕ) (l : ‖w‖ ≤ 1) :
    ∑ D ∈ Collar.block p, gap c D w = (primitive p c w - primitive p c 1).re := by
  have b (t : ℂ) (e : ‖t‖ ≤ 1) :
      (primitive p c t).re = (∑ D ∈ Collar.block p, Real.log ‖c-Arc.extended D t‖)
        - Real.log ‖whole p c 0‖ := by
    rw [← Real.log_exp (primitive p c t).re,← Complex.norm_exp,← whole_ratio h p e,
      norm_div,Real.log_div (norm_ne_zero_iff.mpr (whole_ne h p e))
        (norm_ne_zero_iff.mpr (whole_ne h p (by simp)))]
    congr 1
    rw [whole,Finset.prod_apply,norm_prod,Real.log_prod]
    · rfl
    exact fun D _ ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr (separate h D e))
  simp_rw [gap]
  rw [Finset.sum_sub_distrib,Complex.sub_re,b w l,b 1 (by simp),sub_sub_sub_cancel_right]

@[expose] public def row (c t : ℂ) (p : ℕ) :=
  ∑ D ∈ Collar.block p, gap c D (t^p)

public theorem gap_series (s : InfiniteReturns c) (v : Level c q U V)
    (b : ‖t‖ = 1) (h : t^q = 1) :
    HasSum (row c t) (-(∑' i, change c t i).re) := by
  have a := ((reorder s v b h).map Complex.reCLM.toAddMonoidHom Complex.continuous_re).neg
  refine a.congr_fun fun p ↦ ?_
  symm
  change -((primitive p c 1 - primitive p c (t^p)).re) = _
  rw [row,gap_value (repelling s) p (by rw [norm_pow,b,one_pow]),← Complex.neg_re,neg_sub]
end Phase.Attachment

end
end MandelbrotArea.Periods.Susceptibility

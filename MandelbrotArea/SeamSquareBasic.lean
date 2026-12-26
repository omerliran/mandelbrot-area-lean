module

public import MandelbrotArea.OpenSeamMain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Project the plane to the parameter square
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {r : ℝ} {z w : ℂ} {u t : I} {W : I × I → ℂ} {U : Set (I × I)}
  {f : ℂ → ℂ} {S : Set ℂ}

/-- The product of the interiors of the two parameter intervals. -/
@[expose] public def seamSquare : Set (I × I) := Ioo 0 1 ×ˢ Ioo 0 1

@[expose] public def seamClip (z : ℂ) : I × I :=
  (projIcc 0 1 zero_le_one z.re, projIcc 0 1 zero_le_one z.im)

public theorem seamClip_cont : Continuous seamClip :=
  (continuous_projIcc.comp Complex.continuous_re).prodMk
    (continuous_projIcc.comp Complex.continuous_im)

public theorem seamSquare_open : IsOpen seamSquare :=
  isOpen_Ioo.prod isOpen_Ioo

public theorem seamClip_surj : Surjective seamClip := by
  rintro ⟨u,t⟩
  refine ⟨(u : ℝ) + ((t : ℝ) : ℂ) * Complex.I, ?_⟩
  simp [seamClip, projIcc_of_mem _ u.property, projIcc_of_mem _ t.property]

public theorem seamClip_val
    (h : projIcc (0 : ℝ) 1 zero_le_one r ∈ Ioo (0 : I) 1) :
    (projIcc (0 : ℝ) 1 zero_le_one r : ℝ) = r := by
  rcases le_total r 0 with a|a
  · have e : projIcc 0 1 zero_le_one r = (0 : I) := projIcc_of_le_left _ a
    exact (h.1.ne e.symm).elim
  rcases le_total 1 r with b|b
  · have e : projIcc 0 1 zero_le_one r = (1 : I) := projIcc_of_right_le _ b
    exact (h.2.ne e).elim
  rw [projIcc_of_mem _ (show r ∈ Icc 0 1 from ⟨a,b⟩)]

public theorem seamClip_inj : InjOn seamClip (seamClip ⁻¹' seamSquare) := by
  intro z hz w hw e
  apply Complex.ext
  · exact (seamClip_val hz.1).symm.trans
      ((congrArg (fun p : I × I => (p.1 : ℝ)) e).trans (seamClip_val hw.1))
  · exact (seamClip_val hz.2).symm.trans
      ((congrArg (fun p : I × I => (p.2 : ℝ)) e).trans (seamClip_val hw.2))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface

module

public import MandelbrotArea.SweepFrameMain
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
# Invert all strips before taking sides
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Λ : Type} {M K : Set ℂ} {b u t v r : I} {z : ℂ}
  {l k : Λ} {J : ℂ → ℂ}

public theorem invertAt_inj (a : ℝ) : Injective (invertAt a) :=
  (show LeftInverse (undoAt a) (invertAt a) from undo_invert a).injective

public theorem invertAt_cont (a : ℝ) (h : (a : ℂ) ∉ K) :
    ContinuousOn (invertAt a) K :=
  (continuousOn_id.sub continuousOn_const).inv₀ (by
    intro z hz
    exact sub_ne_zero.mpr (show z ≠ (a : ℂ) from fun e => h (e ▸ hz)))

public theorem Sweep.inverted [Finite Λ] (W : Sweep Λ M)
    (a : ℝ) (m : (a : ℂ) ∉ M) (h : IsCompact M)
    (q : ∀ l p, W.atPt l p ≠ (a : ℂ)) (s : b ∈ Ioo (0 : I) 1)
    (r : ∀ z ∈ invertAt a '' M, RadialAt (invertAt a '' W.trace b) z) :
    Framed (invertAt a '' M) (invertAt a '' W.trace b) := by
  have c (l : Λ) : Continuous (invertAt a ∘ W.atPt l) := by
    exact ((W.cont l).sub continuous_const).inv₀ fun p => sub_ne_zero.mpr (q l p)
  rw [← W.push_trace (invertAt a) (invertAt_inj a) c b] at r ⊢
  exact (W.push _ (invertAt_inj a) c).framed s
    (h.image_of_continuousOn (invertAt_cont a m)) r

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface

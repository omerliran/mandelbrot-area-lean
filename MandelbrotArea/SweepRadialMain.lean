module

public import MandelbrotArea.SweepRadialInverse
public import MandelbrotArea.SweepRadialCancel
public import MandelbrotArea.SweepRadialInvert
public import MandelbrotArea.SweepRadialPole
public import MandelbrotArea.SweepRadialPoint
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
# The inverted diagram from full radial segments
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Λ Idx : Type} {M K D : Set ℂ} {W : Sweep Λ M} {b u t : I} {z y e : ℂ}
  {a r : ℝ} {S : Layout Idx} {J C : ℂ → ℂ}

public theorem Spokes.radial (s : Spokes C K) (d : ClosedChart C D) :
    RadialAt K (C 0) := by
  apply d.radial_at
  intro y hy m r a q
  by_cases w : y = 0
  · subst y
    exact m (by simpa using q)
  obtain ⟨p,n⟩ := spoke_input a hy w
  obtain ⟨e,h,⟨u,f⟩,v⟩ := s _ p n q
  have g := spoke_cancel a h f
  have l : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp hy).le
  have j : C ((‖y‖ : ℂ) * e) ∈ K := v ⟨‖y‖,norm_nonneg _,l⟩
  exact m (g.symm ▸ j)

/-- One pole works for every point of every strip and every closed island,
even when there are isolated marks or no strips. -/
public theorem Sweep.diagram [Finite Λ] [Finite Idx] (W : Sweep Λ S.marks)
    (p : b ∈ Ioo (0 : I) 1) (s : ∀ i, Spokes (S.chart i) (W.trace b)) :
    ∃ a : ℝ, (a : ℂ) ∉ W.trace b ∧
      Framed (invertAt a '' S.marks) (invertAt a '' W.trace b) := by
  obtain ⟨a,m,i,v⟩ := W.pole
  have c : IsCompact S.marks := (finite_range _).isCompact
  refine ⟨a,W.avoid a m v b,W.inverted a m c v p ?_⟩
  rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
  exact ((s j).push (invertAt_inj a)).radial ((S.closedChart j).invert_at (i j))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface

module

public import MandelbrotArea.ReturnFrameNormal
public import MandelbrotArea.ReturnFrameShrink
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# Persistence of the bounds in both dynamical coordinates
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k N : ℕ} {D E V U : Set ℂ} {x y z a c : ℂ} {L δ r σ : ℝ}
  {ψ φ g f : ℂ → ℂ}
variable {b : Sizes} {ι : Type*} {F : Filter ι} {P Q : ι → ℂ → ℂ} {X : ι → ℂ}

/-- A common bound on closed subdisks survives the motion even when
the ceiling depends on the parameter. -/
public theorem bound_persists (u : Ultrafilter ι) {B : ι → ℝ}
    (hr : 0 < r) (q : r < 1) (a : ContinuousOn f disk)
    (c : TendstoLocallyUniformlyOn P f (u : Filter ι) disk)
    (s : ∀ z ∈ f '' disk, ‖z‖ < L) (l : Tendsto B (u : Filter ι) (𝓝 L)) :
    ∀ᶠ i in (u : Filter ι), ∀ z ∈ P i '' closedBall 0 r, ‖z‖ < B i := by
  have t : closedBall (0:ℂ) r ⊆ disk := closedBall_subset_ball q
  have cp := (isCompact_closedBall _ _).image_of_continuousOn (a.mono t)
  obtain ⟨w,y,h⟩ := cp.exists_isMaxOn (Nonempty.image f ⟨0,mem_closedBall_self hr.le⟩)
    continuous_norm.continuousOn
  obtain ⟨d,hd,v⟩ := exists_between (s w (image_mono t y))
  have inside : f '' closedBall 0 r ⊆ ball (0:ℂ) d :=
    fun _ p => mem_ball_zero_iff.mpr ((h p).trans_lt hd)
  filter_upwards [subdisk_inside u q a c isOpen_ball inside,l.eventually (lt_mem_nhds v)]
    with i p e z hz
  exact (mem_ball_zero_iff.mp (p hz)).trans e

public lemma shrink_eq {t : ℝ} (p : 0 < t) (q : t < 1)
    (h : ∀ w ∈ disk, normalized m x (ψ w) = φ (w^2)) :
    ∀ w ∈ disk, normalized m x (shrink ψ t w) = shrink φ (t^2) (w^2) := by
  intro w hw
  rw [shrink,shrink,h _ (shrink_mem p q hw),mul_pow,Complex.ofReal_pow]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows

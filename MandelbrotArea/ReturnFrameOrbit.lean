module

public import MandelbrotArea.ReturnFrameBasic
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
# Orbit equations and compact limits of the scaled quadratic return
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

public lemma mark_next (v : dyn x m ≠ 0) (j : ℕ) :
    (mark m (j+1)).eval x = normalized m x ((mark m j).eval x) := by
  rw [eval_mark,eval_mark,normalized,mul_div_cancel_left₀ _ v,iterate_succ_apply']

public lemma normalized_analytic (m : ℕ) (x : ℂ) : AnalyticOnNhd ℂ (normalized m x) univ := by
  intro z _
  have h : AnalyticAt ℂ (fun w : ℂ => w / dyn x m) z :=
    analyticAt_id.div_const
  exact analyticAt_const.mul (((iterate_entire x (m+1)) _ (mem_univ _)).comp h)

public lemma dyn_tendsto (m : ℕ) (lx : Tendsto X F (𝓝 x)) :
    Tendsto (fun i => dyn (X i) m) F (𝓝 (dyn x m)) := by
  simpa only [Function.comp_def,eval_scale] using ((scale m).continuous.continuousAt (x := x)).tendsto.comp lx

public lemma normalized_tendsto (m : ℕ) (v : dyn x m ≠ 0) {Z : ι → ℂ}
    (lx : Tendsto X F (𝓝 x)) (lz : Tendsto Z F (𝓝 z)) :
    Tendsto (fun i => normalized m (X i) (Z i)) F (𝓝 (normalized m x z)) := by
  have d := dyn_tendsto m lx
  have it (j : ℕ) : Tendsto (fun i => (quad (X i))^[j] (Z i / dyn (X i) m)) F
      (𝓝 ((quad x)^[j] (z / dyn x m))) := by
    induction j with
    | zero => exact lz.div d v
    | succ j ih =>
      simp only [iterate_succ_apply',quad]
      exact (ih.pow 2).add lx
  exact d.mul (it _)

public lemma Frame.first (h : Frame m x ψ φ) : φ 0 = (mark m 1).eval x := by
  have s := h.equation 0 Charts.center_mem
  simpa [h.zero,mark_next h.ne,mark_zero] using s.symm

public lemma Sizes.small (b : Sizes) : b.r^2 < 1 :=
  pow_lt_one₀ b.inner.le b.upper (by decide)

public lemma Sizes.inner_disk (b : Sizes) : closedBall (0:ℂ) b.r ⊆ disk :=
  closedBall_subset_ball b.upper

public lemma Sizes.small_disk (b : Sizes) : closedBall (0:ℂ) (b.r^2) ⊆ disk :=
  closedBall_subset_ball b.small

public lemma Frame.lift (h : Frame m x ψ φ) :
    Lift (normalized m x) φ (ψ '' disk) (φ '' disk) :=
  ⟨h.target,ψ,h.source,h.zero,h.equation⟩

public lemma Weak.maps (h : Weak b m n x ψ φ) :
    MapsTo (normalized m x) (ψ '' disk) (φ '' disk) := h.base.lift.maps

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows

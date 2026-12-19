module

public import MandelbrotArea.RadialSumCutTubeSwap
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Stieltjes inversion on a real segment inside arbitrary compact complex support
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cut

open Susceptibility Rotation Deform
open Real (circleAverage)
open Product (axis Positive particle)
variable {u v : ℂ} {r s M : ℝ}

namespace Tube

variable {t h : ℝ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {X D : α → ℂ}

public lemma shell_integrable (u : Data μ D X M) (t : ℝ) (n : ℕ) :
    Integrable (fun w ↦ D w * shell (pole (X w)) t n) μ := by
  simp only [shell,←mul_div_assoc,mul_sub]
  exact ((disk_integrable' u _ _).sub (disk_integrable' u _ _)).div_const _

public theorem exchange_shell [SFinite μ] (u : Data μ D X M) (t : ℝ) (n : ℕ) :
    shell (transform μ D X) t n = ∫ w, D w * shell (pole (X w)) t n ∂μ := by
  simp only [shell,exchange u,←mul_div_assoc,mul_sub,integral_div,
    integral_sub (disk_integrable' u _ _) (disk_integrable' u _ _)]

public theorem masked [SFinite μ] (u : Data μ D X M) (t : ℝ) (n : ℕ) :
    integral (transform μ D X) t n = ∫ w, D w * mask t n (X w) ∂μ := by
  simp only [← integral_pole,integral,exchange_shell u,mul_sub,
    integral_sub (shell_integrable u _ _) (shell_integrable u _ _)]

public structure Recovers (f : ℂ → ℂ) (t : ℝ) (a : ℂ) : Prop where
  integrable : ∀ c r, IntegrableOn (fun z ↦ z * f (z+c)) (ball (0:ℂ) r)
  result : Tendsto (integral f t) atTop (𝓝 a)

public theorem inversion [SFinite μ] (u : Data μ D X M) (d : 0 ≤ t) :
    Recovers (transform μ D X) t (∫ w, D w * interval t (X w) ∂μ) := by
  refine ⟨disk_integrable u,?_⟩
  have b : Tendsto (fun n ↦ ∫ w, D w * mask t n (X w) ∂μ) atTop
      (𝓝 (∫ w, D w * interval t (X w) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun w ↦ ‖D w‖)
      (fun n ↦ (u.velocity.mul ((mask_cont t n).measurable.comp u.factor)).aestronglyMeasurable)
      u.mass.norm (fun n ↦ Eventually.of_forall fun w ↦ ?_)
      (Eventually.of_forall fun w ↦ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (mask_bound _ _ _)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [detects d (X w)] with n v
    rw [v]
  exact b.congr' (Eventually.of_forall fun n ↦ (masked u t n).symm)

public theorem entire (e : ‖z‖ ≤ 4) : interval 4 z = axis z := by
  suffices g : z.im = 0 ∧ 0 < z.re ∧ z.re ≤ 4 ↔ Positive z by
    rw [interval,axis]
    split_ifs <;> tauto
  refine ⟨fun d ↦ ⟨z.re,d.2.1,?_⟩,?_⟩
  · exact Complex.ext rfl d.1
  rintro ⟨x,h,rfl⟩
  exact ⟨rfl,h,(Complex.re_le_norm (x:ℂ)).trans e⟩

public theorem full [SFinite μ] (u : Data μ D X 4) :
    Recovers (transform μ D X) 4 (∫ w, D w * axis (X w) ∂μ) := by
  have e : (fun w ↦ D w * axis (X w)) =ᵐ[μ] (fun w ↦ D w * interval 4 (X w)) := by
    filter_upwards [u.bound] with w h
    rw [entire h]
  rw [integral_congr_ae e]
  exact inversion u (by norm_num)

end Tube

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum

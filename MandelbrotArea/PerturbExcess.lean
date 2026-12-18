module

public import MandelbrotArea.PerturbLimit
public import MandelbrotArea.ShapeExcess
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# No excess area can accumulate on nonattracting parameters
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

open Renorm.Visits.Punctures
open Shape
variable {H : ↑components} {L : ℝ}

variable {ι : Type*} {l : Filter ι} {C : ι → ↑components} {radii : ι → ℝ}

public lemma late (v : ∀ᶠ i in l, Window (C i) (radii i))
    (h : Tendsto (fun i ↦ radii i * jac (C i)) l atTop) :
    ∀ᶠ i in l, Step (C i) 4 (1/4) := by
  obtain ⟨B,_,t⟩ := Shape.step (by norm_num : (0:ℝ) < 1/4) (by norm_num : (0:ℝ) < 4)
  exact (v.and (h.eventually (eventually_ge_atTop B))).mono fun _ k ↦ t k.1 k.2

public theorem total_area (v : ∀ᶠ i in l, Window (C i) (radii i))
    (h : Tendsto (fun i ↦ radii i * jac (C i)) l atTop) :
    Tendsto (fun i ↦ volume.real (attractors (C i))) l (𝓝 (volume.real attracting)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (exact_limit v h)
  filter_upwards [late v h] with i hi
  rw [Real.norm_eq_abs]
  exact abs_sum ((complete hi).sub original_sum.1)

public lemma attractor_finite (H : ↑components) : volume (attractors H) ≠ ⊤ :=
  measure_ne_top_of_subset (inter_subset_left.trans (domain_bounded H)) measure_closedBall_lt_top.ne

public lemma excess_identity (H : ↑components) :
    volume.real (attractors H \ attracting) =
      volume.real (attractors H) - volume.real attracting +
        volume.real (attracting \ attractors H) := by
  have b := measureReal_sdiff_add_inter attracting_open.measurableSet (attractor_finite H)
  have t := measureReal_sdiff_add_inter (attractors_measurable H)
    (measure_ne_top_of_subset all_subset Interior.finite_M)
  rw [inter_comm] at t
  unfold attracting at b ⊢
  linarith only [b,t]

public theorem no_excess [l.IsCountablyGenerated] (v : ∀ᶠ i in l, Window (C i) (radii i))
    (h : Tendsto (fun i ↦ radii i * jac (C i)) l atTop) :
    Tendsto (fun i ↦ volume.real (attractors (C i) \ attracting)) l (𝓝 0) := by
  simp only [excess_identity]
  simpa only [sub_self,zero_add] using
    ((total_area v h).sub_const (volume.real attracting)).add (deficit v h)

public theorem symmetric [l.IsCountablyGenerated] (v : ∀ᶠ i in l, Window (C i) (radii i))
    (h : Tendsto (fun i ↦ radii i * jac (C i)) l atTop) :
    Tendsto (fun i ↦ volume.real (symmDiff (attractors (C i)) attracting)) l (𝓝 0) := by
  have t := (no_excess v h).add (deficit v h)
  rw [add_zero] at t
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun _ ↦ measureReal_union_le _ _) t

public theorem on_exceptional [l.IsCountablyGenerated] (v : ∀ᶠ i in l, Window (C i) (radii i))
    (h : Tendsto (fun i ↦ radii i * jac (C i)) l atTop) :
    Tendsto (fun i ↦ volume.real (exceptional ∩ attractors (C i))) l (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (no_excess v h)
  exact Eventually.of_forall fun i ↦ measureReal_mono (fun _ k ↦ ⟨k.2,k.1.2⟩)
    (measure_ne_top_of_subset sdiff_subset (attractor_finite _))

end
end MandelbrotArea.Periods.Perturbation

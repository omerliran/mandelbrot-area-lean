module

public import MandelbrotArea.ShapeAffine
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Ray.Misc.Complex
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
A uniform cardioid area law for isolated centers
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

public theorem chart_control (p : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ↑components} {R : ℝ}, Window H R →
      B ≤ R*jac H → NearCurve (chart H) δ := by
  obtain ⟨B,h,m⟩ := uniform (show 0 < δ^2/32 by positivity)
  refine ⟨B,h,?_⟩
  intro H R k t w u
  rw [show chart H w - Interior.parameter w = (base H w - 2*Interior.parameter w)/2 by
    unfold chart; ring,norm_div,Complex.norm_two]
  linarith only [m k t w u]

public theorem area (p : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ↑components} {R : ℝ}, Window H R →
      B ≤ R*jac H → |jac H^2 * volume.real H.val - 3*π/2| < ε := by
  let δ := min (1/2) (ε/(128*π))
  have l : 0 < δ := by unfold δ; positivity
  have q : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have d : δ * (128*π) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨B,h,m⟩ := chart_control l
  refine ⟨B,h,?_⟩
  intro H R v t
  have b := area_stability l q (chart_analytic H) (m v t)
  rw [chart_image,project_area] at b
  obtain ⟨y,z⟩ := abs_le.mp b
  exact abs_lt.mpr ⟨by linarith only [p,d,y],by linarith only [p,d,z]⟩

public theorem area_limit {ι : Type*} {l : Filter ι} {U : ι → ↑components} {r : ι → ℝ}
    (v : ∀ᶠ i in l, Window (U i) (r i))
    (h : Tendsto (fun i ↦ r i * jac (U i)) l atTop) :
    Tendsto (fun i ↦ jac (U i)^2 * volume.real (U i).val) l (𝓝 (3*π/2)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε p
  obtain ⟨B,_,m⟩ := area p
  filter_upwards [v,h.eventually (eventually_ge_atTop B)] with i u t
  rw [Real.dist_eq]
  exact m u t

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits

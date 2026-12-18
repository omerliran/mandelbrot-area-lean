module

public import MandelbrotArea.PerturbRadial
public import MandelbrotArea.MarkedRadial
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
# Interchanging the window limit and the full unweighted sum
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

public theorem uniform_estimate (p : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ↑components} {R : ℝ}, Window H R → B ≤ R*jac H →
      totalError H < ε := by
  let r := min (1/2) (ε/(1+4*allowance))
  have b : 0 ≤ allowance := measureReal_nonneg
  have l : 0 < r := by unfold r;positivity
  have m : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have s : 4*allowance*r < ε := by
    have k := (le_div_iff₀ (by positivity : 0 < 1+4*allowance)).mp
      (show r ≤ ε/(1+4*allowance) from min_le_right _ _)
    linarith only [l,k]
  obtain ⟨B,v,u⟩ := Shape.step (by positivity : 0 < r/8) (by norm_num : (0:ℝ) < 128)
  exact ⟨B,v,fun w t ↦ (all_periods l m (u w t)).2.trans_lt s⟩

variable {ι : Type*} {l : Filter ι} {C : ι → ↑components} {radii : ι → ℝ}

public theorem exact_limit (v : ∀ᶠ i in l, Window (C i) (radii i))
    (h : Tendsto (fun i ↦ radii i * jac (C i)) l atTop) :
    Tendsto (fun i ↦ totalError (C i)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨B,_,t⟩ := uniform_estimate p
  filter_upwards [v,h.eventually (eventually_ge_atTop B)] with i hi b
  have z : 0 ≤ totalError (C i) := tsum_nonneg (fun _ ↦ abs_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg z]
  exact t hi b

public theorem unweighted (v : ∀ᶠ i in l, Window (C i) (radii i))
    (h : Tendsto (fun i ↦ radii i * jac (C i)) l atTop) :
    Tendsto (fun i ↦ ∑' w : UnitPoint, ‖localAtom (C i) w.val - scaledRadial w.val‖)
      l (𝓝 0) ∧
    Tendsto (fun i ↦ ∑' w : UnitPoint, localAtom (C i) w.val) l (𝓝 radialTotal) := by
  have t := (exact_limit v h).const_mul 2
  rw [mul_zero] at t
  have b : Tendsto (fun i ↦ atomError (C i)) l (𝓝 0) := squeeze_zero'
    (Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun i ↦ (variation (C i)).2) t
  exact ⟨b,tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun i ↦ sum_bound (C i)) b)⟩

open Contacts.Marked in
public theorem from_branch (v : ∀ᶠ i in l, Continues (C i) (radii i))
    (h : Tendsto (fun i ↦ radii i * jac (C i)) l atTop) :
    Tendsto (fun i ↦ totalError (C i)) l (𝓝 0) ∧
    Tendsto (fun i ↦ atomError (C i)) l (𝓝 0) ∧
    Tendsto (fun i ↦ localTotal (C i)) l (𝓝 radialTotal) := by
  obtain ⟨r,u,w⟩ := extract v h
  exact ⟨exact_limit u w,unweighted u w⟩

public theorem realize :
    ∃ C : ℕ → ↑components, (∀ n, period (C n) = n+3) ∧
      Tendsto (fun i ↦ totalError (C i)) atTop (𝓝 0) ∧
      Tendsto (fun i ↦ atomError (C i)) atTop (𝓝 0) ∧
      Tendsto (fun i ↦ localTotal (C i)) atTop (𝓝 radialTotal) := by
  obtain ⟨V,m,g⟩ := exists_family
  have t := Eventually.of_forall (f:=atTop) (fun n ↦ (m n).2)
  exact ⟨V,fun n ↦ (m n).1,exact_limit t g,unweighted t g⟩

end
end MandelbrotArea.Periods.Perturbation

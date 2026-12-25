module

public import MandelbrotArea.PlaneCoefficientMeasure
public import MandelbrotArea.Parapuzzle
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Ray.Analytic.Holomorphic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Piecewise
import Ray.Hartogs.Hartogs
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Integral.Average

import Ray.Multibrot.Basic
import Ray.Multibrot.Isomorphism
import Ray.Misc.Cobounded
/-!
# Comparison of critical escape rates under bounded displacement
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Variation
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Gluing Rim DiskIndex Corridor Seam Bornology
open MandelbrotArea.Periods.Parapuzzle.Collar
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {φ ψ : ℂ → ℂ}
variable {D : Set (ℂ × ℂ)} {W Y : Set ℂ} {P : ℂ × ℂ → ℂ → ℂ} {J : ℂ → ℂ → ℂ} {p : ℂ × ℂ}
variable {L : ℂ → Set ℂ}
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  {u : Z} {A : Z → ℂ → ℂ}
variable {ρ : ℂ → ℂ} {B₀ : (ℂ × ℂ) × ℂ → ℂ}
variable {Δ : ℂ × ℂ → ℂ → ℂ}
variable {B₁ C₁ : Set ℂ}
variable {Φ Ψ : ℂ ≃ₜ ℂ} {t : ℂ × ℂ}
open MomentDbar Normalize
variable {A₀ : ℂ ≃ₜ ℂ}

variable {J₀ L₀ : ℂ × ℂ → ℂ → ℂ} {q : ℂ × ℂ}

variable {D₀ : ℂ →L[ℝ] ℂ} {β : ℂ → ℝ} {v : ℂ}

variable {H₁ H₂ Y₀ : ℂ ≃ₜ ℂ} {S₁ S₂ U₁ U₂ V₁ V₂ : Set ℂ}

open AccessPlane
open MandelbrotArea.Periods.Susceptibility.Phase.Blocks.TestResponse
variable {τ : ℂ} {L : ℂ → ℂ ≃ₜ ℂ} {D₁ : ℂ →L[ℝ] ℂ}

open RiemannSphere OneDimension Renorm.Julia
open scoped OnePoint RiemannSphere
public lemma escape (d : paramPotential c < 1) :
    Tendsto (point c c) atTop (cobounded ℂ) := by
  have t : Tendsto (fun n ↦ value c (point c c n)) atTop (𝓝 0) := by
    simp only [value_iter,← paramPotential_eq_value]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (paramPotential_pos c).le d).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2))
  refine tendsto_cobounded.mpr fun r ↦ ?_
  let R := max r 0
  obtain ⟨z,_,e⟩ := (isCompact_closedBall (0:ℂ) R).exists_isMinOn
    ⟨0,mem_closedBall_self (le_max_right _ _)⟩ (value_cont c).continuousOn
  filter_upwards [t.eventually_lt_const (value_pos c z)] with n i
  exact lt_of_not_ge fun j ↦ i.not_ge (e (mem_closedBall_zero_iff.mpr (j.trans (le_max_left _ _))))

public lemma asymptotic (h : Tendsto (point c c) atTop (cobounded ℂ)) :
    Tendsto (fun n ↦ paramPotential c ^ 2^n * ‖point c c n‖) atTop (𝓝 1) := by
  have l : Tendsto (fun z : ℂ ↦ value c z * ‖z‖) (cobounded ℂ) (𝓝 1) :=
    potential_tendsto 2 c
  simpa only [Function.comp_def,value_iter,← paramPotential_eq_value] using l.comp h

public lemma compare (h : ∀ n, ‖point a a n - point b b n‖ ≤ B) :
    paramPotential b ≤ paramPotential a := by
  by_contra! e
  have d := e.trans_le (paramPotential_le_one _)
  have m := escape d
  have u : Tendsto (point b b) atTop (cobounded ℂ) := by
    refine tendsto_cobounded.mpr fun r ↦ ?_
    filter_upwards [tendsto_cobounded.mp m (r+B)] with n l
    linarith [norm_sub_norm_le (point a a n) (point b b n),h n]
  have p := paramPotential_pos a
  have q := paramPotential_pos b
  have l : Tendsto (fun n : ℕ ↦ paramPotential a ^ 2^n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one p.le d).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2))
  have k : Tendsto (fun n : ℕ ↦ (paramPotential a / paramPotential b) ^ 2^n)
      atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one q).mpr e)).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2))
  have j : Tendsto (fun n ↦ paramPotential a ^ 2^n * ‖point b b n‖) atTop (𝓝 0) := by
    have r := k.mul (asymptotic u)
    rw [zero_mul] at r
    refine r.congr' (Eventually.of_forall fun n ↦ ?_)
    rw [div_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ q.ne')]
  have y := j.add (l.mul_const B)
  rw [zero_mul,add_zero] at y
  have : (1:ℝ) ≤ 0 := le_of_tendsto_of_tendsto' (asymptotic m) y fun n ↦ by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [norm_sub_norm_le (point a a n) (point b b n),h n]
  exact one_pos.not_ge this

end Variation
end
end MandelbrotArea.Periods.Parapuzzle

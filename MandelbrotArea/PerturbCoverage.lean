module

public import MandelbrotArea.PerturbScore
public import MandelbrotArea.CoverageFrontier
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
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
# Coverage with power growth transported to a window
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

namespace Model
variable (A : Model H T e)

public lemma transfer_growth (h : x ∈ closure attracting) (u : x ∉ attracting)
    (d : 0 < L) (p : 0 < K) (t : score x U ≤ K * L ^ (exponent e)⁻¹) :
    score (A.transform x) (A.copy U) ≤ ((64*K) ^ exponent e / 64) * L := by
  have q := A.transfer h u t
  rw [← mul_assoc 64,Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul d.le,inv_mul_cancel₀ (exponent_pos A.radius).ne',Real.rpow_one,
    mul_div_right_comm] at q
  exact q

public theorem coverage (h : x ∈ closure attracting) (u : x ∉ attracting)
    {C : ℕ → ↑components} (i : Injective C) (p : 0 < K)
    (t : ∀ j : ℕ, score x (C j) ≤ K*((j:ℝ)+1) ^ (exponent e)⁻¹) :
    Ample (A.transform x) :=
  ample_of_scores (fun j ↦ A.copy (C j)) (A.inj.comp i)
    (show 0 < (64*K) ^ exponent e / 64 by positivity)
    (fun j ↦ A.transfer_growth h u (by positivity) p (t j))

public theorem coverage_of_power (h : x ∈ closure attracting) (u : x ∉ attracting)
    {C : ℕ → ↑components} (i : Injective C) (p : 0 < K)
    (m : δ*(1+‖e‖) ≤ 1-‖e‖) (t : ∀ j : ℕ, score x (C j) ≤ K*((j:ℝ)+1) ^ δ) :
    Ample (A.transform x) := by
  have v : δ ≤ (exponent e)⁻¹ := by rw [exponent,inv_div];exact (le_div_iff₀ (by positivity)).mpr m
  exact A.coverage h u i p fun j ↦ (t j).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by simp) v) p.le)

public lemma is_boundary (h : x ∈ closure attracting) (u : x ∉ attracting) :
    A.transform x ∈ frontier M := by
  have k := A.image_exceptional h u
  have t : A.trace x e ∈ closure (attractors H) := by
    rw [← A.target_eq,← A.toAtlas.target_eq A.radius]
    exact ⟨_,(A.trace_spec h).2.2 e A.radius,rfl⟩
  have v : A.transform x ∈ closure attracting :=
    MapsTo.closure (f:=lift H) (s:=attractors H) (fun _ s ↦ s.2)
      (continuous_iff_continuousAt.mpr fun z ↦ (lift_analytic H z).continuousAt) t
  exact ⟨subset_closure k.1,fun m ↦ k.2 (by
    exact ReturnRatio.at_closure m v)⟩

end Model

end
end MandelbrotArea.Periods.Perturbation

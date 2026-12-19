module

public import MandelbrotArea.RimReturnPlaneBranchQuadratic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# A disk weight adapted to the point of maximum
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
namespace Punctured
variable {D₀ E₁ E₂ : Set ℂ} {y₀ : ℂ} {N₀ : ℕ}
namespace Branch
open scoped ComplexConjugate
variable {σ₀ : Type} [Fintype σ₀] {D₁ : σ₀ → ℂ → ℂ} {y₁ : Fin 6 → ℂ}
@[expose] public def gap (r : ℝ) (c z : ℂ) := r^2-‖z-c‖^2

@[expose] public def weight (r : ℝ) (c x z : ℂ) :=
  (((r^2:ℝ) - conj (x-c)*(z-c))/((gap r c x):ℂ))^6

public lemma positive (p : 0 < r) (u : x ∈ ball c r) : 0 < gap r c x := by
  rw [mem_ball,dist_eq_norm] at u
  exact sub_pos.mpr (by nlinarith [norm_nonneg (x-c)])

public lemma at_centre (p : 0 < gap r c x) : weight r c x x = 1 := by
  rw [weight,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_sub,← show gap r c x = r^2-‖x-c‖^2 by rfl,
    div_self (Complex.ofReal_ne_zero.mpr p.ne'),one_pow]

public lemma analytic_weight (r : ℝ) (c x z : ℂ) :
    AnalyticAt ℂ (weight r c x) z := by
  apply AnalyticAt.pow
  simp only [div_eq_mul_inv]
  exact (analyticAt_const.sub (analyticAt_const.mul
    (analyticAt_id.sub analyticAt_const))).mul analyticAt_const

private lemma disk_identity (r : ℝ) (c x z : ℂ) :
    ‖((r^2:ℝ):ℂ) - conj (x-c)*(z-c)‖^2 =
      gap r c x*gap r c z + r^2*‖z-x‖^2 := by
  rw [← show z-c-(x-c) = z-x by ring]
  simp only [gap,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im]
  ring

private lemma cube_estimate {d : ℝ} (p : 0 < s) (q : s/2 ≤ t) (m : 0 ≤ d)
    (h : d ≤ s^2/2) :
    (s*t+d)^3/(s^2)^3*s^3 ≤ (1+14*d/s^2)*t^3 := by
  have j : 0 < t := by linarith
  have g : 0 < s*t := by positivity
  have l : 0 ≤ d/(s*t) := by positivity
  have u : d/(s*t) ≤ 1 := by
    rw [div_le_iff₀ g]
    nlinarith only [h,mul_le_mul_of_nonneg_left q p.le]
  have w : d/(s*t) ≤ 2*d/s^2 := by
    rw [div_le_div_iff₀ g (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left q (mul_nonneg p.le m)]
  have V (x : ℝ) (l : 0 ≤ x) (h : x ≤ 1) : (1+x)^3 ≤ 1+7*x := by
    nlinarith only [mul_le_mul_of_nonneg_left h l, mul_le_mul_of_nonneg_left h (sq_nonneg x)]
  calc
    _ = (1+d/(s*t))^3*t^3 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [mul_div_assoc] at w ⊢; linarith only [V _ l u,w]) (by positivity)

public lemma weighted (p : 0 < gap r c x) :
    ∀ᶠ z in 𝓝 x, ‖weight r c x z‖ * gap r c x ^ 3 ≤
      (1+14*r^2/(gap r c x)^2*‖z-x‖^2)*gap r c z^3 := by
  have v : Continuous (gap r c) := by unfold gap; fun_prop
  have w : Continuous (fun z : ℂ ↦ r^2*‖z-x‖^2) := by fun_prop
  filter_upwards [v.continuousAt.eventually (lt_mem_nhds (half_lt_self p)),
    w.continuousAt.eventually (gt_mem_nhds
      (show r^2*‖x-x‖^2 < gap r c x^2/2 by simpa using half_pos (pow_pos p 2)))]
    with z u i
  rw [weight,norm_pow,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,
    div_pow,show 6 = (2:ℕ)*3 by rfl,pow_mul,pow_mul,disk_identity]
  have D := cube_estimate p u.le (mul_nonneg (sq_nonneg _) (sq_nonneg _)) i.le
  convert D using 2
  ring

public lemma weighted_deriv (p : 0 < gap r c x)
    (a : ∀ i, AnalyticAt ℂ (D₁ i) x) (u : ∀ i, D₁ i x ≠ 0)
    (h : ∀ᶠ z in 𝓝 x, gap r c z^3 * ∑ i, ‖D₁ i z‖ ≤
      gap r c x^3 * ∑ i, ‖D₁ i x‖) (j : σ₀) :
    gap r c x^2 * ‖deriv (fun z ↦ weight r c x z*D₁ j z) x‖^2 ≤
      56*r^2*(∑ i, ‖D₁ i x‖)*‖D₁ j x‖ := by
  let Y := fun i z ↦ weight r c x z*D₁ i z
  have A : ∀ i, AnalyticAt ℂ (Y i) x := fun i ↦
    (analytic_weight _ _ _ _).mul (a i)
  have H : ∀ i, Y i x = D₁ i x := by simp [Y,at_centre p]
  have B : ∀ i, Y i x ≠ 0 := fun i ↦ (H i).symm ▸ u i
  let M := ∑ i, ‖D₁ i x‖
  have J : ∀ᶠ z in 𝓝 x, (∑ i, ‖Y i z‖) ≤ (∑ i, ‖Y i x‖)+
      14*r^2/(gap r c x)^2*M*‖z-x‖^2 := by
    filter_upwards [h,weighted p] with z m k
    simp only [H,Y,norm_mul,← Finset.mul_sum]
    apply le_of_mul_le_mul_left _ (pow_pos p 3)
    have P := mul_le_mul_of_nonneg_right k (show 0 ≤ ∑ i, ‖D₁ i z‖ by positivity)
    have Q := mul_le_mul_of_nonneg_left m
      (show 0 ≤ 1+14*r^2/(gap r c x)^2*‖z-x‖^2 by positivity)
    unfold M
    linarith only [P,Q]
  have V := tangent A B J j
  rw [H] at V
  unfold M at V
  change gap r c x^2 * ‖deriv (Y j) x‖^2 ≤ _
  field_simp at V
  linarith only [V]

end Branch

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

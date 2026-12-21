module

public import MandelbrotArea.RimReturnPlaneFlatStationary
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
# A quadratic Schwarz estimate for the stationary multiplier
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
namespace Exchange
open Exterior.Sweep
variable {V A₁ A₂ W₀ : Set ℂ} {h₀ ξ₀ L₀ d₀ M₀ : ℝ} {o : ℂ}
open Punctured
variable {r₁ : ι → ℝ} {U₁ : ι → Set ℂ}
variable {Γ : ℝ → ℝ}
namespace Duration
variable {K₀ L₁ : ℝ} {s₀ : ℂ} {τ₁ : ι → ℕ} {G₀ Y₀ : ι → ℂ → ℂ}
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Reach
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
open Continuation Duo
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

/-- Schwarz's lemma of order two in a half plane. -/
public lemma stationary_half_plane (b : 0 < B)
    (u : AnalyticOnNhd ℂ f (ball 0 1)) (e : f 0 = 0) (d : deriv f 0 = 0)
    (h : ∀ z ∈ ball (0:ℂ) 1, (f z).re ≤ B) (m : z ∈ ball (0:ℂ) 1) :
    ‖f z‖ ≤ ‖z‖^2 * ‖2*(B:ℂ) - f z‖ := by
  let g := fun z ↦ f z / (2*(B:ℂ) - f z)
  have t (z) (m : z ∈ ball (0:ℂ) 1) : 2*(B:ℂ)-f z ≠ 0 := by
    have w : 0 < (2*(B:ℂ)-f z).re := by
      simp only [Complex.sub_re,Complex.mul_re,Complex.re_ofNat,Complex.ofReal_re,
        Complex.im_ofNat,zero_mul,sub_zero]
      linarith [h z m]
    exact fun s ↦ by rw [s,Complex.zero_re] at w; exact lt_irrefl _ w
  have v : DifferentiableOn ℂ g (ball (0:ℂ) 1) :=
    u.differentiableOn.div (u.differentiableOn.const_sub _) t
  have k : MapsTo g (ball (0:ℂ) 1) (closedBall (g 0) 1) := by
    intro z m
    rw [show g 0 = 0 by simp [g,e],mem_closedBall_zero_iff]
    unfold g
    rw [norm_div]
    apply div_le_one_of_le₀ _ (norm_nonneg _)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    suffices (f z).re * (f z).re ≤ (2*B-(f z).re)*(2*B-(f z).re) by
      simpa [Complex.sq_norm,Complex.normSq_apply]
    nlinarith [h z m]
  have a := (u 0 (mem_ball_self one_pos)).differentiableAt.hasDerivAt
  have j : deriv g 0 = deriv f 0 / (2*(B:ℂ)) := by
    have l := (a.fun_div (a.const_sub (2*(B:ℂ))) (t 0 (mem_ball_self one_pos))).deriv
    simp only [e,zero_mul,sub_zero] at l
    refine l.trans ?_
    have : (B:ℂ) ≠ 0 := by exact_mod_cast b.ne'
    field_simp
  have H : HasDerivAt g 0 0 := by
    have w := (v.differentiableAt (ball_mem_nhds (0:ℂ) one_pos)).hasDerivAt
    rwa [j,d,zero_div] at w
  have F := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n:=1)
    v k (by simpa only [smul_zero,sub_zero,pow_one] using H.isLittleO.norm_right) m
  rw [show g 0 = 0 by simp [g,e],dist_zero_right,dist_zero_right,div_one,one_mul] at F
  exact (div_le_iff₀ (norm_pos_iff.mpr (t z m))).mp (by rwa [← norm_div])

public lemma stationary_closed (b : 0 ≤ B)
    (u : AnalyticOnNhd ℂ f (ball 0 1)) (e : f 0 = 0) (d : deriv f 0 = 0)
    (h : ∀ z ∈ ball (0:ℂ) 1, (f z).re ≤ B) (m : z ∈ ball (0:ℂ) 1) :
    ‖f z‖ ≤ ‖z‖^2 * ‖2*(B:ℂ) - f z‖ := by
  have v : Continuous (fun x : ℝ ↦ ‖z‖^2 * ‖2*(x:ℂ) - f z‖) := by fun_prop
  apply ge_of_tendsto (v.continuousWithinAt (x:=B) (s:=Ioi B))
  filter_upwards [self_mem_nhdsWithin] with x j
  exact stationary_half_plane (b.trans_lt j) u e d (fun _ a ↦ (h _ a).trans j.le) m

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

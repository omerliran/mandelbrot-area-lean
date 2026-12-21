module

public import MandelbrotArea.RimReturnPlaneFlatSchwarz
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
# Quadratic control of a holomorphic logarithm of the limiting multiplier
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

/-- An analytic choice of the logarithm satisfies the quadratic
half-plane bound, including in the unit-modulus case. -/
public theorem exterior (u : AnalyticOnNhd ℂ G (ball 0 1))
    (h : ∀ z ∈ ball (0:ℂ) 1, 1 ≤ ‖G z‖) (q : deriv G 0 = 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 1) ∧
      (∀ z ∈ ball (0:ℂ) 1, G z = Complex.exp (g z)) ∧
      ∀ z ∈ ball (0:ℂ) 1, (1-‖z‖^2)*‖g z - g 0‖ ≤ 2*‖z‖^2*Real.log ‖G 0‖ := by
  have z₀ := mem_ball_self (x:=(0:ℂ)) one_pos
  have b := Real.log_nonneg (h 0 z₀)
  obtain ⟨g,v,_,e⟩ := u.exists_log fun z m ↦ norm_pos_iff.mp (one_pos.trans_le (h z m))
  have w (z) (m : z ∈ ball (0:ℂ) 1) : Real.log ‖G z‖ = (g z).re := by
    rw [e _ m,Complex.norm_exp,Real.log_exp]
  have r : AnalyticOnNhd ℂ (fun z ↦ g 0 - g z) (ball 0 1) :=
    fun z m ↦ analyticAt_const.sub (v z m)
  have t := (v 0 z₀).differentiableAt.hasDerivAt
  have s := (t.cexp.congr_of_eventuallyEq
    (show G =ᶠ[𝓝 0] fun z ↦ Complex.exp (g z) from (isOpen_ball.eventually_mem z₀).mono e)).deriv
  have d := (mul_eq_zero.mp (s.symm.trans q)).resolve_left (Complex.exp_ne_zero _)
  have D : deriv (fun z ↦ g 0 - g z) 0 = 0 := by
    rw [(t.const_sub (g 0)).deriv,d,neg_zero]
  refine ⟨g,v,e,?_⟩
  intro z m
  have V := stationary_closed b r (sub_self _) D (by
    intro y x
    rw [Complex.sub_re,← w _ z₀,← w _ x]
    exact sub_le_self _ (Real.log_nonneg (h y x))) m
  have F := V.trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _))
  rw [norm_mul,Complex.norm_two,Complex.norm_real,Real.norm_of_nonneg b] at F
  rw [norm_sub_rev]
  linarith only [F]

public theorem quadratic (L : Ultrafilter ι) (s : InfiniteReturns c) (f : ¬Ample c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε) :
    ∃ G g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun v ↦ Revisit.lagSlope c (κ₀ v) (I₀ v) (J₁ v)) G
        (L:Filter ι) (ball 0 1) ∧ (∀ z ∈ ball (0:ℂ) 1, 1 ≤ ‖G z‖) ∧
      (∀ z ∈ ball (0:ℂ) 1, G z = Complex.exp (g z)) ∧
      ∀ z ∈ ball (0:ℂ) 1, (1-‖z‖^2)*‖g z - g 0‖ ≤ 2*‖z‖^2*Real.log ‖G 0‖ := by
  obtain ⟨G,u,H,y,q⟩ := stationary L s f b₀ t e w
  obtain ⟨g,a,r,F⟩ := exterior u y q
  exact ⟨G,g,a,H,y,r,F⟩

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

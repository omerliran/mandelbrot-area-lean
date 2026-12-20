module

public import MandelbrotArea.RimReturnPlaneMotionSample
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
# A fixed number of passes in the expanding disk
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
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
variable {I₀ J₁ : ι → ℕ}

/-- Every fixed number of samples converges to the marked point. -/
public theorem sample_limit (s : InfiniteReturns c) (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in l, Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε) (n : ℕ) :
    Tendsto (fun v ↦ sample (I₀ v) (J₁ v) n c) l (𝓝 1) := by
  obtain ⟨A,p,F⟩ := FlightWindow.source b₀
  have U := one_pos.trans_le p
  have V := one_pos.trans_le t
  let d := η/(16*T*A)
  have P : 0 < d := by unfold d; positivity
  let K := (1+8*T/d)^n
  have C : 0 < K := by unfold K; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε q
  let γ := min (d/16) (ε/2/A) / K
  have Q : 0 < γ := by unfold γ; positivity
  have I : K*γ ≤ d/16 := by
    unfold γ
    rw [mul_div_cancel₀ _ C.ne']
    exact min_le_left ..
  have J : K*γ ≤ ε/2/A := by
    unfold γ
    rw [mul_div_cancel₀ _ C.ne']
    exact min_le_right ..
  filter_upwards [w _ Q] with v y
  have Ω := F s y.1 (norm_nonneg _)
  have G := repeat_gap Ω t P le_rfl y.2 Q (m:=n) (by
    change 16*(K*γ) ≤ d
    linarith only [I])
  have a := norm_pos_iff.mpr (s.no_center (κ₀ v))
  have b := norm_pos_iff.mpr (s.no_center (I₀ v))
  have h := Ω.earlier _ (y.2.first.le.trans y.2.last)
  rw [Moment.point,Moment.point,scale_dist,div_le_iff₀ a] at G
  rw [Ω.final] at h
  have W := G.trans (mul_le_mul_of_nonneg_left h (mul_pos C Q).le)
  have Z := scale_dist (critical (I₀ v) c)
    (critical (I₀ v+n*(J₁ v-I₀ v)) c) (critical (I₀ v) c)
  rw [div_self (s.no_center _)] at Z
  rw [sample,Z,div_lt_iff₀ b]
  apply W.trans_lt
  rw [← mul_assoc]
  apply mul_lt_mul_of_pos_right _ b
  exact ((le_div_iff₀ U).mp J).trans_lt (half_lt_self q)

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

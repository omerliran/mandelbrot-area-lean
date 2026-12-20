module

public import MandelbrotArea.RimReturnPlaneBridgeStable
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
# Inverse branch criterion in normalized coordinates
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
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

public theorem normalized_lift (b : 1 ≤ B) (a : 0 < α) (p : 0 < r) (l : r < 1)
    (N : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c x z : ℂ} {k n : ℕ} {d R : ℝ} {W : Set ℂ} {χ : ℂ → ℂ},
      InfiniteReturns c → Shielded c k B → 0 < R → W ⊆ ball 0 R →
      0 ∉ W → Univalent.Sheet χ → MapsTo χ Renorm.disk W → x ∈ χ '' ball 0 r →
      (∀ j, Moment.point c k j ∈ W → After c k A j) →
      (visits c (critical k c*x) (region (critical k c) W) n).card ≤ N →
      Avoid c (critical k c) z n α → 0 < n → (quad c)^[n] z / critical k c = χ 0 →
      0 < d → d ≤ ‖deriv χ 0‖/8 →
      ∃ G, Lift c G ((quad c)^[n] z) n (‖critical k c‖*d) ∧ G ((quad c)^[n] z) = z := by
  obtain ⟨A,q,J⟩ := chart_lift b a p l N
  refine ⟨A,q,?_⟩
  intro c x z k n d R W χ s h P M Y H S X L F G t Z u v
  let o := critical k c
  let f : ℂ → ℂ := fun y ↦ o*χ y
  have T : o ≠ 0 := s.no_center k
  have U := norm_pos_iff.mpr T
  have I : Univalent.Sheet f := ⟨fun y g ↦ analyticAt_const.mul (H.ana _ g),
    fun _ g _ w e ↦ H.inj g w (mul_left_cancel₀ T e)⟩
  have V : MapsTo f Renorm.disk (region o W) := by
    intro y m
    change o*χ y/o ∈ W
    rw [mul_div_cancel_left₀ _ T]
    exact S m
  have C : o*x ∈ f '' ball 0 r := by
    obtain ⟨y,m,rfl⟩ := X
    exact ⟨y,m,rfl⟩
  have Q : region o W ⊆ ball 0 (R*‖o‖) := by
    intro y m
    have B := mem_ball_zero_iff.mp (M m)
    rwa [norm_div,div_lt_iff₀ U,← mem_ball_zero_iff] at B
  have D : (0:ℂ) ∉ region o W := fun e ↦ Y (by simpa [region] using e)
  have E : (quad c)^[n] z = f 0 := by rw [show f 0 = o*χ 0 from rfl,← Z,mul_div_cancel₀ _ T]
  obtain ⟨g,g₁,g₂⟩ := J s h (mul_pos P U) Q D I V C L F G t E
  rw [E]
  refine ⟨g,recenter g₁ (mul_pos U u) ?_,g₂⟩
  have B := (((H.ana 0 Charts.center_mem).differentiableAt.hasDerivAt).const_mul o).deriv
  change deriv f 0 = o*deriv χ 0 at B
  rw [dist_self,add_zero,B,norm_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left v U.le

end Bridge
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

module

public import MandelbrotArea.RimReturnPlaneTurningDisk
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
/-!
# Zeros forced by nonlinear motion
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

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

namespace Clear
namespace Turning
open Revisit Pivot Still

/-- If motion is macroscopic but its linear term is sufficiently
small, the derivative and the divided difference must each vanish
in any prescribed neighborhood in scaled coordinates. -/
public theorem force (m : 0 < M) (p : 0 < α) (v : α < 1)
    (u : 0 < δ) (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {c a : ℂ} {R r : ℝ} {g : ℂ → ℂ},
      0 < R → 0 < r → Differentiable ℂ g →
      (∀ z ∈ closedBall c R, ‖g z-g c‖ ≤ M*r) → R*‖deriv g c‖ ≤ η*r →
      dist a c ≤ α*R → ε*r < ‖g a-g c‖ →
      (∃ z ∈ ball c (δ*R), deriv g z = 0) ∧
        ∃ w ∈ ball c (δ*R), dslope g c w = 0 := by
  let γ := min δ (1/2)
  have b : 0 < γ := lt_min u (by norm_num)
  have j : γ ≤ 1/2 := min_le_right ..
  obtain ⟨τ,q,A⟩ := Still.interpolate p v (div_pos b (show (0:ℝ) < 4 by norm_num)) m e
  obtain ⟨η,t,H⟩ := small_quarter (M:=2*M) (by positivity) q
  refine ⟨η,t,?_⟩
  intro c a R r g y h hg C L D F
  have U : ball c (γ*R) ⊆ ball c (R/2) :=
    ball_subset_ball (by linarith only [mul_le_mul_of_nonneg_right j y.le])
  have V : ball c (γ*R) ⊆ ball c (δ*R) :=
    ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left ..) y.le)
  have W : ‖deriv g c‖ ≤ η*(r/R) := by
    rw [← mul_div_assoc,le_div_iff₀ y,mul_comm]
    exact L
  have X : γ/4*R = γ*R/4 := by ring
  have K {z : ℂ} (Z : z ∈ closedBall c (γ/4*R)) :
      τ*(r/R)*‖z-c‖ ≤ τ*r := by
    apply le_trans (mul_le_mul_of_nonneg_left (show ‖z-c‖ ≤ R from ?_) (by positivity))
    · rw [mul_assoc,div_mul_cancel₀ _ y.ne']
    rw [← dist_eq_norm]
    linarith only [mem_closedBall.mp Z,mul_le_mul_of_nonneg_right j y.le,y]
  have S := A (F:=fun z ↦ g z-g c) (a:=a) y h.le (hg.sub_const _) C
  rw [X] at S K
  constructor
  · by_contra! N
    have J := H (c:=c) (F:=deriv g) (mul_pos b y) (div_pos h y)
      (fun z _ ↦ (hg.analyticAt z).deriv) (fun z Z ↦ (disk hg y h m C (U Z)).1)
      W (fun z Z ↦ N _ (V Z))
    apply F.not_ge
    refine S ?_ D
    intro z Z
    exact (Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hg x)
      J (convex_closedBall ..) (mem_closedBall_self (by positivity)) Z).trans (K Z)
  by_contra! N
  have J := H (c:=c) (F:=dslope g c) (mul_pos b y) (div_pos h y)
    (fun z _ ↦ (hg.analyticAt z).dslope) (fun z Z ↦ (disk hg y h m C (U Z)).2)
    (by rwa [dslope_same]) (fun z Z ↦ N _ (V Z))
  apply F.not_ge
  refine S ?_ D
  intro z Z
  rw [← sub_smul_dslope, norm_smul, mul_comm]
  exact (mul_le_mul_of_nonneg_right (J _ Z) (norm_nonneg _)).trans (K Z)
end Turning
end Clear

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

module

public import MandelbrotArea.RimReturnPlaneMassCoverage
public import MandelbrotArea.RimReturnGapHullTrap
public import MandelbrotArea.RimReturnGapHullLast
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

/-!
# A record bounds the derivative at each earlier zero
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

/-- If an earlier depth has a nearby zero, then the distant record
minimum cannot have a zero surrounding it on the same scale. This
bounds the derivative at every such earlier zero. -/
public theorem at_zero (b : 1 ≤ B) (a : 1 ≤ C) :
    ∃ A K : ℝ, 1 ≤ A ∧ 1 ≤ K ∧ ∀ {c x : ℂ} {k h i : ℕ},
      InfiniteReturns c → Shielded c k B → h < k →
      (∀ j ≤ h, ‖critical h c‖ ≤ ‖critical j c‖) →
      A*‖critical k c‖ < ‖critical h c‖ → i < h →
      (quad c)^[i] x = 0 → dist x c ≤ C*‖critical k c‖^2 →
        dist x c * ‖deriv ((quad c)^[i]) x‖ ≤ K*‖critical h c‖ := by
  obtain ⟨A,y,H⟩ := insulation b (K:=3*C) (T:=12*C) (by linarith) (by linarith)
  obtain ⟨D,u,G⟩ := circle_upper
  let K := 101376 * π * D
  refine ⟨A,max 1 K,y,le_max_left ..,?_⟩
  intro c x k h i s U g m Z l X V
  have r := norm_pos_iff.mpr (s.no_center k)
  have p := norm_pos_iff.mpr (s.no_center h)
  have q := one_pos.trans_le a
  have o := mul_pos q (sq_pos_of_pos r)
  have e : 0 < dist x c := dist_pos.mpr (by
    rintro rfl
    exact s.no_center i ((critical_eq _ _).trans X))
  have J (z : ℂ) (W : (quad c)^[h] z = 0) :
      dist z x < dist x c/4 ∨ 2*dist x c < dist z x := by
    right
    by_contra! F
    have Y : dist z c ≤ 3*C*‖critical k c‖^2 := by
      linarith only [V,F,dist_triangle z x c]
    exact (H s U g m Z W Y).earlier i l x (mem_ball.mpr (by linarith only [o,V])) X
  have N := PhaseHull.all_earlier s.exceptional_mem.2 e (mul_pos (one_pos.trans_le u) p)
    (G e (dist_comm c x) m J p) l.le X
  rw [(state c x i).2.deriv]
  change dist x c*‖mulAt c x i‖ ≤ _
  rw [← mul_assoc] at N
  exact N.trans (mul_le_mul_of_nonneg_right (le_max_right ..) p.le)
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

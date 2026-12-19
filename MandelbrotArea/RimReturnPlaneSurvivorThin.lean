module

public import MandelbrotArea.RimReturnPlaneSurvivorFixed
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
# Arbitrarily small local cut costs without shrinking the target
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
namespace Survivor
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

public lemma BranchAt.thin (h : BranchAt c y R i f g)
    (p : 1024*R ≤ ‖y‖) (m : v ∈ Renorm.disk) (t : g v = c) (a : 0 < A)
    (u : 0 < ε)
    (b : (stretch (1-ε^2)+1)*‖critical k c‖^2 ≤ A*dist (g 0) c)
    (d : After c k A i) :
    1-‖v‖ ≤ ε^2 := by
  by_contra! e
  obtain ⟨z,q,l⟩ := h.hole p d
  have H := h.source.opposite q (mem_ball_zero_iff.mp m)
  rw [t,dist_comm c] at H
  have Y := H.trans (mul_le_mul_of_nonneg_right
    (stretch_mono (norm_nonneg _) (by linarith only [e] : ‖v‖ ≤ 1-ε^2)
      (sub_lt_self _ (sq_pos_of_pos u))) dist_nonneg)
  have W := mul_le_mul_of_nonneg_left ((dist_triangle (g 0) z c).trans
    (add_le_add_left Y _)) a.le
  have Q : 0 < stretch (1-ε^2)+1 := by unfold stretch; positivity
  linarith only [W,b,mul_lt_mul_of_pos_left l Q]

/-- Smaller loss at each cut from a deeper omitted preimage.
The same target disk is used at every depth. -/
public lemma Segment.thin (s : Segment c y z k n A R)
    (g₀ : Encounter c y z n R i g v) (u : 0 < ε)
    (w : ∀ l < n, (stretch (1-ε^2)+1)*‖critical k c‖^2 ≤ A*‖(quad c)^[l] z‖^2) :
    1-‖v‖ ≤ ε^2 := by
  obtain ⟨_,b⟩ := g₀.branch
  refine b.thin s.size g₀.inside g₀.hits s.positive u ?_ (s.depth i g₀.post)
  have h := g₀.time
  rw [g₀.orbit,show n-i=n-(i+1)+1 by omega,iterate_succ_apply',quad,dist_eq_norm,
    add_sub_cancel_right,norm_pow]
  exact w _ (by omega)

end Survivor

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

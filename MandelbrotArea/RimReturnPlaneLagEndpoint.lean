module

public import MandelbrotArea.RimReturnPlaneLagFinite
public import MandelbrotArea.RimReturnGapNearTest
public import MandelbrotArea.RimReturnGapRotorModel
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
# Forward branches before a strong endpoint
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
namespace ExpansionGap
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

open Bridge
variable {σ₀ J₁ I₀ : ι → ℕ}

open Gap.Rotor Gap.RigidReturn.Extension
variable {ζ₁ κ₁ : ℝ} {q : ℕ} {𝒜 : ℕ → ℝ}

/-- Initial disks for transfers are available at every intermediate time. -/
public lemma initial_inj (H : Base c k L) (b : n ≤ k) :
    InjOn ((quad c)^[n]) (ball c (L^2/4)) := by
  intro x a y d E
  apply H.clear.inj a d
  have F := congrArg ((quad c)^[k-n]) E
  rwa [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel b] at F

public lemma upper_endpoint (H : Base c k L) (g : 0 < n) (b : n ≤ k)
    (l : dist (critical n c) c ≤ T*L^2) : ‖dyn c n‖ ≤ 16*T := by
  have J := koebe_quarter' ((iterate_entire c n).mono (subset_univ _)) (initial_inj H b)
  rw [← critical_eq,(state c c n).2.deriv] at J
  change ball (critical n c) (L^2/4*‖dyn c n‖/4) ⊆ _ at J
  have P := H.pos
  by_contra! w
  have W : c ∈ ball (critical n c) (L^2/4*‖dyn c n‖/4) := by
    rw [mem_ball,dist_comm]
    linarith only [l,mul_lt_mul_of_pos_right w (sq_pos_of_pos P)]
  obtain ⟨x,a,E⟩ := J W
  apply H.clear.avoids (n-1) (by omega) x a
  rw [← Nat.sub_add_cancel g,iterate_succ_apply',quad] at E
  exact sq_eq_zero_iff.mp (add_right_cancel (E.trans (zero_add _).symm))

/-- A scale at a visit with a later lower derivative bound. -/
public lemma step_branch (H : Base c k L) (l : m ≤ n) (b : n ≤ k) :
    InjOn ((quad c)^[n-m]) (ball (critical m c) (‖dyn c m‖*L^2/16)) ∧
    (quad c)^[n-m] (critical m c) = critical n c ∧
    ‖deriv ((quad c)^[n-m]) (critical m c)‖ * ‖dyn c m‖ = ‖dyn c n‖ := by
  refine ⟨?_,?_,?_⟩
  · rw [show ‖dyn c m‖*L^2/16 = L^2/4*‖dyn c m‖/4 by ring]
    exact Revisit.branch l (initial_inj H (l.trans b)) (initial_inj H b)
  · rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l,critical_eq]
  have J := congrArg norm (dyn_add c m (n-m))
  rw [Nat.sub_add_cancel l,norm_mul] at J
  exact J.symm

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

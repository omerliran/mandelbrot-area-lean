module

public import MandelbrotArea.RimReturnPlaneMotionDistance
public import MandelbrotArea.RimReturnPlaneMotionShift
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
# Extending clearance one return interval at a time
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

/-- To extend a center-free disk by one more lag, it suffices to keep
the ratio close to one on a prescribed compact fraction of that disk.
The separation threshold does not depend on the disk radius. -/
public theorem preserve (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (m : ℕ) (p : 0 < α) (u : α < 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ {c : ℂ} {k i j : ℕ} {ε R : ℝ},
      InfiniteReturns c → Shielded c k B → Revisit c k i j T η ε → ε ≤ d → 0 < R →
      Schottky.clear c R (k+m*(j-i)+1) → ∀ a ∈ closedBall c (α*R),
      dist (critical j a / critical i a) 1 ≤ d →
      ∀ n < k+(m+1)*(j-i)+1, critical n a ≠ 0 := by
  obtain ⟨d,K,q,h,H⟩ := precritical_distance b₀ t e m
  let L := 2*α/(1-α)
  have F := one_pos.trans_le (Punctures.cost_one h L)
  refine ⟨min d (1/(2*Punctures.cost L K)),lt_min q (by positivity),?_⟩
  intro c k i j ε R s y z o r V a A G n w
  have C : Punctures.Core c R (α*R) ((1-α)*R) L := by
    refine ⟨mul_pos (by linarith) r,by linarith,?_⟩
    unfold L
    exact le_of_eq (by field_simp)
  have J := C.inside A
  have B₁ := z.last
  have B₂ := z.first
  by_cases W : n ≤ k+m*(j-i)
  · exact V a J _ (Nat.lt_succ_of_le W)
  intro X
  rw [Nat.succ_mul] at w
  have Q := visible V (mul_pos p r).le C A h B₂ (by omega)
    (H s y z (o.trans (min_le_left ..))) (by omega : k+m*(j-i) < n) (by omega) X
  have E := V a J i (by omega)
  have Z := scale_dist (critical i a) (critical j a) (critical i a)
  rw [div_self E,dist_comm (critical j a)] at Z
  rw [Z,div_le_iff₀ (norm_pos_iff.mpr E)] at G
  have I := G.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (norm_nonneg _))
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)] at I
  linarith only [I,Q,norm_pos_iff.mpr E]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

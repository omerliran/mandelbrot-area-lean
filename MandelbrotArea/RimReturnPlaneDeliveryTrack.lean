module

public import MandelbrotArea.RimReturnPlaneDeliveryShell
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
# Tracking the entire orbit through the first departure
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
namespace Delivery
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

open Duo

/-- Split an arbitrary position into a phase and the start of a block
strictly before the last lag. -/
lemma block (a : i < j) (p : i < n) (q : n ≤ i+m*(j-i)) :
    ∃ w < m, ∃ h, i ≤ h ∧ h ≤ j ∧ n = h+w*(j-i) := by
  induction m with
  | zero => rw [zero_mul] at q;omega
  | succ m ih =>
    rw [Nat.succ_mul] at q
    rcases le_or_gt n (i+m*(j-i)) with u|u
    · obtain ⟨w,h,e,K⟩ := ih u
      exact ⟨w,h.trans m.lt_succ_self,e,K⟩
    exact ⟨m,m.lt_succ_self,n-m*(j-i),by omega,by omega,by omega⟩

/-- Every orbit position up through the departing lag, with no restriction
on its phase or on its own derivative, comes from the original disk. -/
public theorem track (Ω : Source c k r R A B δ) (t : 1 ≤ T)
    (p : 0 < ν) (u : 16*ν ≤ 1) (v : ν ≤ α*A) (g : Revisit c k i j T η ε)
    (l : ∀ w < m, dist (Moment.point c k (i+w*(j-i))) (Moment.point c k i) ≤
       ν*η/(16*T*A)) (q : n ≤ i+m*(j-i)) :
    Moment.point c k n ∈ tube c k j α := by
  have a : ν*R ≤ α*‖critical k c‖^2 := by
    rw [Ω.final,← Ω.scale,← mul_assoc]
    exact mul_le_mul_of_nonneg_right v Ω.clear.pos.le
  rcases le_or_gt n i with f|f
  · exact ⟨n,f.trans g.first.le,c,mem_ball_self ((mul_pos p Ω.clear.pos).trans_le a),
      by rw [← critical_eq,Moment.point]⟩
  obtain ⟨w,h,y,f₁,f₂,J⟩ := block g.first f q
  have G := l w h
  rw [Moment.point,Moment.point,scale_dist,Ω.final] at G
  obtain ⟨z,Z,E⟩ := Duo.lift_point t Ω.norm p u Ω (g.first.le.trans g.last)
    g.strong g.bounded G
  refine ⟨y,f₂,z,ball_subset_ball a Z,?_⟩
  have Y : y-i+(i+w*(j-i)) = n := by omega
  unfold Moment.point
  congr 1
  rw [← Y,critical_eq,iterate_add_apply,← critical_eq,← E,← iterate_add_apply,
    Nat.sub_add_cancel f₁]

end Delivery

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

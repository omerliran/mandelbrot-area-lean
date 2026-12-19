module

public import MandelbrotArea.RimReturnPlaneDuoLift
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
# Longer univalent towers from one strong return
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
variable {l₁ l₂ i₁ i₂ j₁ j₂ : ℕ} {Z : Set ℂ} {C₀ C₁ : ℝ}

namespace Revisit

/-- If a whole disk can be lifted backwards by one lag, the same disk
inherits both injectivity and exclusion of zero for an extra lag. -/
public theorem transfer_disk (Ω : Source c k r R A B δ)
    (l : i ≤ j) (h : j ≤ k) (f : k ≤ n) (p : 0 < ρ) (o : ρ ≤ R)
    (C : ClearDisk c n μ) (F : ∀ z ∈ ball c ρ,
      ∃ x ∈ ball c μ, (quad c)^[i] x = (quad c)^[j] z) :
    ClearDisk c (n+(j-i)) ρ := by
  have b : ball c ρ ⊆ ball c R := ball_subset_ball o
  have y : j ≤ n+(j-i) := by omega
  refine ⟨p,?_,?_⟩
  · intro z m w t H
    obtain ⟨x,u,d⟩ := F z m
    obtain ⟨x₁,u₁,d₁⟩ := F w t
    rw [reduce_lag l y d,reduce_lag l y d₁,Nat.add_sub_cancel] at H
    exact Ω.injective h (b m) (b t) (d.symm.trans
      ((congrArg ((quad c)^[i]) (C.inj u u₁ H)).trans d₁))
  intro m a z v
  by_cases g : m ≤ k
  · exact Ω.clear.avoids m g z (b v)
  obtain ⟨x,u,d⟩ := F z v
  rw [reduce_lag l (show j ≤ m by omega) d]
  exact C.avoids _ (by omega) _ u

public theorem extra_disks (Ω : Source c k r R A B δ) (t : 1 ≤ T)
    (s : Revisit c k i j T η ε) (q : 0 < α) (a : α ≤ 1)
    (y : (8*T+1)*α ≤ η/(16*T*A)) (u : ε ≤ α^m/16) :
    ClearDisk c (k+m*(j-i)) (α^m/16*R) := by
  have p := Ω.clear.pos
  have d (m : ℕ) : α^m ≤ 1 := pow_le_one₀ q.le a
  induction m with
  | zero =>
    rw [zero_mul,add_zero,pow_zero]
    exact Ω.clear.shrink (by positivity) (by linarith)
  | succ m ih =>
    have W : ε ≤ α^m/16 := u.trans (div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one q.le a m.le_succ) (by norm_num))
    rw [Nat.succ_mul,← add_assoc]
    rw [pow_succ, mul_div_right_comm] at u ⊢
    refine transfer_disk Ω s.first.le s.last (Nat.le_add_right _ _) (by positivity)
      ?_ (ih W) (fun _ z ↦ lift_lag Ω t s (by positivity) ?_ q a y u z)
    · apply mul_le_of_le_one_left p.le
      exact (mul_le_of_le_one_right (by positivity) a).trans (by linarith only [d m])
    linarith only [d m]

end Revisit

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

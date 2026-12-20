module

public import MandelbrotArea.RimReturnPlaneMotionGeneral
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
# Size control for a moving root of arbitrary depth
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
/-- Control the size of an arbitrary moving root from its initial
size. Its depth can exceed the range of the disk free of centers. -/
public theorem root_height (basis : Nearest c R k Y) (h : Punctures.Core c R r D H)
    (w : Pull c R (m+1) Z) (o : 0 ≤ r) (q : a ∈ closedBall c r)
    (b₀ : 1 ≤ B) (t : ‖Z c‖^2 ≤ B*dist (Y c) c) :
    ‖Z a‖^2 ≤ Punctures.cost H B * dist (Y a) a := by
  let W (z : ℂ) := quad z (Z z)
  have V : Pull c R m W := w.forward
  have K (z : ℂ) : W z-z = (Z z)^2 := by unfold W; rw [quad,add_sub_cancel_right]
  have E (z : ℂ) : dist (W z) z = ‖Z z‖^2 := by rw [dist_eq_norm,K,norm_pow]
  rw [← E c] at t
  rw [← E a]
  obtain ⟨i,l,u⟩ := basis.root
  by_cases g : m ≤ k
  · exact compare_roots basis.free h g l V u (mem_closedBall_self o) q b₀ t
  have J (z : ℂ) (d : z ∈ ball c R) : W z-z ≠ Y z-z := by
    intro f
    apply V.simple_root (by omega : i < m) d
    change (quad z)^[i] (W z) = 0
    rw [sub_left_inj.mp f]
    exact u.ends _ d
  rw [dist_eq_norm,dist_eq_norm] at t ⊢
  apply (Rescaling.carry (f:=fun z ↦ W z-z) (g:=fun z ↦ Y z-z) h
    (mem_closedBall_self o) q b₀ (V.ana.fun_sub analyticOnNhd_id)
    (u.ana.fun_sub analyticOnNhd_id) _ (fun _ e ↦ basis.nonzero e) J).upper t
  intro z v
  rw [K]
  exact pow_ne_zero _ (w.simple_root (Nat.zero_lt_succ m) v)

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

module

public import MandelbrotArea.RimReturnPlaneSurvivorBarrier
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
# Returning to the original tube until a compact target is met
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

open Duo Delivery
variable {σ₀ : ι → ℕ}

/-- The only way to leave the finite tube is through a specified
compact target. This is a statement about each actual orbit. -/
@[expose] public def gate (c : ℂ) (k j : ℕ) (α : ℝ) (S : Set ℂ) :=
  ∀ z : ℂ, z/critical k c ∈ tube c k j α → z ∉ physical (critical k c) S →
    quad c z/critical k c ∈ tube c k j α

public theorem shield (Ω : Source c k r R A B δ) (t : 1 ≤ T)
    (g : Revisit c k i j T η ε) (p : 0 < ν) (w : 16*ν ≤ 1)
    (u : dist (Moment.point c k i) x ≤ d)
    (l : 2*d ≤ ν*η/(16*T*A)) (v : 8*ν*T+ε+d ≤ ρ) :
    gate c k j (ν/A) (closedBall x ρ \ ball x d) := by
  have a := Ω.returns.no_center k
  have E : ν/A*‖critical k c‖^2 = ν*R := by
    rw [Ω.final,← Ω.scale,← mul_assoc,div_mul_cancel₀ _ (one_pos.trans_le Ω.norm).ne']
  rintro z ⟨m,h,y,b,q⟩ N
  have H := (div_left_inj' a).mp q
  rcases h.eq_or_lt with f|f
  · subst m
    have Z := Reach.entry Ω g.last g.next p w (E ▸ b)
    rw [H] at Z
    have K : z/critical k c ∈ closedBall x ρ := by
      rw [mem_closedBall]
      exact (dist_triangle _ (Moment.point c k j) _).trans
        (by linarith only [Z,g.gap,u,v,
          dist_triangle (Moment.point c k j) (Moment.point c k i) x])
    have m : dist (z/critical k c) x < d := by
      by_contra e
      exact N ⟨_,⟨K,e⟩,mul_div_cancel₀ _ a⟩
    have J : dist (z/critical k c) (Moment.point c k i) ≤ ν*η/(16*T*A) :=
      (dist_triangle_right _ _ x).trans (by linarith only [m,u,l])
    rw [Moment.point,scale_dist,Ω.final] at J
    obtain ⟨y,j,Y⟩ := Duo.lift_point t Ω.norm p w Ω (g.first.le.trans g.last)
      g.strong g.bounded J
    exact ⟨i+1,g.first,y,E.symm ▸ j,by rw [iterate_succ_apply',Y]⟩
  exact ⟨m+1,f,y,b,by rw [iterate_succ_apply',H]⟩

end Survivor

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

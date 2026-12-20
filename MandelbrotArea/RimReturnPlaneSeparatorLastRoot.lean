module

public import MandelbrotArea.RimReturnPlaneSeparatorLastNear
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
# Preimages at a bounded multiple of the matched period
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
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span
open Punctures.Contacts

open Gap.ContactsAtScale
open Gap.Rotor Sweep.NearlyNeutral
namespace WeakReturn
variable {Q h j₀ : ℕ} {W₁ : ι → ℂ} {κ₁ : ℝ}

open Extension

/-- From a marked cycle at the last visit, reach zero after a
bounded number of passes. The bound is independent of the lag. -/
public lemma last_root (p : 0 < α) (D : 0 < d) (κ : ℝ) :
    ∃ M : ℕ, 0 < M ∧ ∀ {c z : ℂ} {k Q : ℕ}, InfiniteReturns c →
      Base c k (α*‖critical k c‖) →
      Sweep.NearlyNeutral.Match c k M (α*‖critical k c‖) κ 1
        (min (1/2) (d^2/2)) k (Q,z) →
      ∃ m, 0 < m ∧ m ≤ M ∧ ∃ x, (quad c)^[m*Q] x = 0 ∧
        dist x (critical k c) ≤ d*‖critical k c‖ := by
  have e : 0 < d^2/2 := by positivity
  obtain ⟨M,u,F⟩ := Sweep.NearlyNeutral.root
    (show 1 ≤ (1/α)^2+1 by linarith only [sq_nonneg (1/α)]) e κ
  refine ⟨M,u,?_⟩
  intro c z k Q s b H
  have a := b.pos
  have g := pow_le_pow_left₀ a.le (b.earlier _ le_rfl) 2
  obtain ⟨l,_,v,w,t,_⟩ := H
  change dist z (critical (k+1) c) < _ at t
  have L := t.trans_le (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _))
  have V := dist_triangle (critical (k+1) c) z c
  rw [dist_comm (critical (k+1) c) z] at V
  have X : (α*‖critical k c‖)^2/4 ≤ dist z c := by
    linarith only [V,g,L,square_distance c k,sq_nonneg (α*‖critical k c‖)]
  have Y : dist z c ≤ ((1/α)^2+1)*(α*‖critical k c‖)^2 := by
    rw [add_mul,one_mul,← mul_pow,show 1/α*(α*‖critical k c‖) = ‖critical k c‖ by field_simp]
    linarith only [dist_triangle z (critical (k+1) c) c,L,square_distance c k,
      sq_nonneg (α*‖critical k c‖)]
  obtain ⟨m,h,h₀,y,U,Z⟩ := F b s X Y l v w.returns w.repels.le
  obtain ⟨x,W,J⟩ := root_near c y (critical k c)
  have V₁ : 0 < m*Q := Nat.mul_pos h w.pos
  refine ⟨m,h,h₀,x,?_,?_⟩
  · rw [← Nat.sub_add_cancel V₁,← Nat.succ_eq_add_one,iterate_succ_apply,W]
    exact Z
  apply le_of_sq_le_sq _ (by positivity)
  change dist x (critical k c)^2 ≤ dist y (critical (k+1) c) at J
  rw [mul_pow]
  have T := t.trans_le (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _))
  linarith only [J,mem_ball.mp U,dist_triangle y z (critical (k+1) c),T,
    mul_le_mul_of_nonneg_left g (sq_nonneg d)]

end WeakReturn

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

module

public import MandelbrotArea.RimReturnPlaneSeparatorTurn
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
# Selecting a periodic orbit with uniform local control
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

public lemma turn_profile (t : 1 ≤ T) (q : 0 < ε) (α : ℝ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      (0 < α → α ≤ 1 → ∀ {c x : ℂ} {i k m : ℕ} {L κ ρ : ℝ},
        Base c k L → InfiniteReturns c → 0 < ρ → ρ ≤ α →
        Balanced c k i m L (T+1) κ d α → dist (critical m c) x ≤ d*L^2 →
        ∃ z, Turn c z (i-m) (ρ*L^2/64) ∧ dist z x < ε*L^2) := by
  by_cases H : 0 < α ∧ α ≤ 1
  · let η := min ε (α/128)
    have a := H.1
    have p : 0 < η := by unfold η;positivity
    obtain ⟨d,D,U,J⟩ := Sweep.NearlyNeutral.close 1 t a H.2 p
    refine ⟨min d η,lt_min D p,(min_le_left ..).trans U,?_⟩
    intro _ _ c x i k m L κ ρ B s r h Y E
    have o := B.pos
    have X := Y.mono (min_le_left d η)
    obtain ⟨z,G,g,_⟩ := J B s X
      (E.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _)))
    refine ⟨z,?_,g.trans_le (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _))⟩
    refine turn (by positivity) (by positivity) ?_ Y.inverse ?_ G ?_
    · linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg L)]
    · linarith only [(X.ratio s).1,U]
    · have f : min d η ≤ α/128 := (min_le_right ..).trans (min_le_right ..)
      linarith only [g,E,dist_triangle_right z (critical m c) x,
        mul_le_mul_of_nonneg_right f (sq_nonneg L),
        mul_le_mul_of_nonneg_right (show η ≤ α/128 from min_le_right ..) (sq_nonneg L),
        show 0 < α*L^2 by positivity]
  exact ⟨1,one_pos,le_rfl,fun a b ↦ (H ⟨a,b⟩).elim⟩

public theorem choose_turn (t : 1 ≤ T) (p : 0 < κ₁) (w : 32768*κ₁ ≤ 1)
    (v : 1024*κ₁*(T+1) ≤ 1) (q : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ θ : ℝ, 0 < θ ∧
      ∀ {c x : ℂ} {k j : ℕ} {L : ℝ}, Base c k L → InfiniteReturns c → j ≤ k+1 →
        Sweep.AtPoint c x j L θ → dist x c ≤ T*L^2 →
        ∃ Q < j, Label c k L κ₁ Q ∧ ∃ z, Turn c z Q (ρ*L^2/64) ∧ dist z x < ε*L^2 := by
  choose d o r F using turn_profile t q
  obtain ⟨ρ,l,θ,g,_,J⟩ := balanced_floor t p w v (e:=d) (fun α _ _ ↦ ⟨o α,r α⟩)
  have H := lt_min l one_pos
  refine ⟨min ρ 1,H,min_le_right ..,θ,g,?_⟩
  intro c x k j L B s b A m
  obtain ⟨α,e,z,i,I,m,Y,Z⟩ := J B s b A m
  have U := Y.start
  have V := Y.stop
  exact ⟨i-m,by omega,Y.label,F α (l.trans_le e) z B s H ((min_le_left ..).trans e) Y Z⟩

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

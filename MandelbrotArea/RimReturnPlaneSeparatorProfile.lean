module

public import MandelbrotArea.RimReturnPlaneSeparatorLocalMap
public import MandelbrotArea.RimReturnGapNearBalanced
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
# A positive lower bound for the inverse disk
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
public theorem balanced_floor (t : 1 ≤ T) (p : 0 < κ₁) (w : 32768*κ₁ ≤ 1)
    (v : 1024*κ₁*(T+1) ≤ 1) {e : ℝ → ℝ} (u : ∀ α > 0, α ≤ 1 → 0 < e α ∧ e α ≤ 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ {c x : ℂ} {k j : ℕ} {L : ℝ}, Base c k L →
        InfiniteReturns c → j ≤ k+1 → Sweep.AtPoint c x j L θ → dist x c ≤ T*L^2 →
        ∃ α : ℝ, ρ ≤ α ∧ α ≤ 1 ∧ ∃ i ≤ j, ∃ m,
          Balanced c k i m L (T+1) κ₁ (e α) α ∧ dist (critical m c) x ≤ e α*L^2 := by
  obtain ⟨N,G⟩ := Base.label_ceiling p (by linarith only [w])
  have Y (n b : ℕ) (h : N ≤ n+b) :
      ∃ ρ : ℝ, 0 < ρ ∧ ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
        ∀ {c x : ℂ} {k j : ℕ} {L : ℝ}, Base c k L →
          InfiniteReturns c → j ≤ k+1 → Sweep.AtPoint c x j L θ → dist x c ≤ T*L^2 →
          High c k L κ₁ b j → ∃ α : ℝ, ρ ≤ α ∧ α ≤ 1 ∧ ∃ i ≤ j, ∃ m,
            Balanced c k i m L (T+1) κ₁ (e α) α ∧ dist (critical m c) x ≤ e α*L^2 := by
    induction n generalizing b with
    | zero =>
      refine ⟨1,one_pos,1,one_pos,le_rfl,?_⟩
      intro c x k j L B s _ _ _ H
      obtain ⟨I,l,F⟩ := H
      have := G (I:=I) B s (fun q a ↦ (F q a).2)
      omega
    | succ n ih =>
      obtain ⟨ρ,o,d,a,v₀,F⟩ := ih (b+1) (by omega)
      have D : 0 < d/128 := by positivity
      have M : d/128 ≤ 1 := by linarith only [v₀]
      obtain ⟨θ,l,z,J⟩ := Sweep.NearlyNeutral.step t p w v a v₀ (u _ D M).1 (u _ D M).2
      refine ⟨min (d/128) ρ,lt_min D o,θ,l,z,?_⟩
      intro c x k j L B s m h₀ r W
      rcases J B s m h₀ r with A|⟨b₀,O,K,i,I,V⟩
      · exact ⟨_,min_le_left ..,M,A⟩
      obtain ⟨α,g,y,i₀,Z,X⟩ := F B s ((I.le.trans O).trans m) V r ((W.mono O).insert K I)
      exact ⟨α,(min_le_right ..).trans g,y,i₀,Z.trans (I.le.trans O),X⟩
  obtain ⟨ρ,o,θ,l,z,J⟩ := Y N 0 le_rfl
  refine ⟨ρ,o,θ,l,z,?_⟩
  intro c x k j L B s m h r
  exact J B s m h r ⟨∅,by simp⟩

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

module

public import MandelbrotArea.RimReturnPlaneSeparatorLocalMap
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
# Landing disks away from the frontier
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

public lemma inside_ball (u : IsOpen U) (m : (0:ℂ) ∈ U)
    (n : ¬∃ z ∈ frontier U, ‖z‖ < r) (p : 0 < r) :
    ball (0:ℂ) r ⊆ U := by
  have H : ball (0:ℂ) r ⊆ U ∪ (closure U)ᶜ := by
    intro z h
    by_cases j : z ∈ U
    · exact Or.inl j
    right
    exact fun b ↦ n ⟨z,⟨b,by rwa [u.interior_eq]⟩,mem_ball_zero_iff.mp h⟩
  intro x j
  by_contra d
  have a := (H j).resolve_left d
  obtain ⟨z,_,g,y⟩ := (convex_ball (0:ℂ) r).isPreconnected U (closure U)ᶜ u
    isClosed_closure.isOpen_compl H ⟨0,mem_ball_self p,m⟩ ⟨x,j,a⟩
  exact y (subset_closure g)

public lemma landing (s : InfiniteReturns c) (κ ν : ι → ℕ) (X : ι → ℂ) (v : ι)
    (a : (quad c)^[ν v+1] z = 0) (h : dist z (X v) < ε*‖critical (κ v) c‖) :
    ∃ y : ℂ, ‖y‖ < ε ∧ critical (κ v) c*(basePoint c κ X v+y) = z ∧
      segment c κ ν (basePoint c κ X) v y = 0 := by
  have q := norm_pos_iff.mpr (s.no_center (κ v))
  let y := (z-X v)/critical (κ v) c
  have f : critical (κ v) c*(basePoint c κ X v+y) = z := by
    unfold y
    rw [center s,mul_div_cancel₀ _ (s.no_center _),add_sub_cancel]
  refine ⟨y,?_,f,?_⟩
  · unfold y
    rwa [norm_div,div_lt_iff₀ q,← dist_eq_norm]
  rw [segment,returns,f,a,zero_div]

public lemma physical (s : InfiniteReturns c) (κ ν : ι → ℕ) (X : ι → ℂ) (v : ι)
    (a : segment c κ ν (basePoint c κ X) v z = 0) (h : ‖z‖ < ε)
    (g : ‖deriv (segment c κ ν (basePoint c κ X) v) z‖ ≤ C) :
    ∃ x, (quad c)^[ν v+1] x = 0 ∧ dist x (X v) < ε*‖critical (κ v) c‖ ∧
      ‖mulAt c x (ν v+1)‖ ≤ C := by
  have p := norm_pos_iff.mpr (s.no_center (κ v))
  rw [segment,returns,div_eq_zero_iff] at a
  rw [slope_at s,(state _ _ _).2.deriv] at g
  refine ⟨_,a.resolve_right (s.no_center _),?_,g⟩
  rw [center s,dist_eq_norm,add_sub_cancel_left,norm_mul,mul_comm]
  exact mul_lt_mul_of_pos_right h p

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

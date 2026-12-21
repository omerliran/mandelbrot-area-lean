module

public import MandelbrotArea.RimReturnPlaneMassEarly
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

/-!
# Coverage using only positive masses at a collision and an earlier center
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
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

/-- A sufficient coverage test using the positive weights only.
The gap tolerance is fixed before the bounds on visits. Only
cumulative masses up to the center under consideration are tested. -/
public theorem mesh_coverage (s : InfiniteReturns c) (b : 1 ≤ B) (v : 0 < L)
    (H : ∀ ε : ℝ, 0 < ε → ∃ T η A M θ : ℝ,
      1 ≤ T ∧ 0 < η ∧ 1 < A ∧ 1 ≤ M ∧ 0 < θ ∧
      ∀ δ : ℝ, 0 < δ → ∃ k i j n : ℕ, Shielded c k B ∧ Revisit c k i j T η δ ∧
        A*‖dyn c i‖ ≤ ‖dyn c j‖ ∧ n ≤ k ∧ weights c k*proximity c n ≤ L*‖critical k c‖^2 ∧
        ∀ l ≤ n, ε*weights c k < weights c l →
          ∃ m ≤ k, ‖critical m c‖ ≤ M*‖critical k c‖ ∧ θ ≤ ‖dyn c (m+1)‖ ∧
            |weights c l-weights c m| ≤ ε*weights c k) : Ample c := by
  by_contra f
  obtain ⟨ε,_,e,_,J⟩ := hole s f b v
  obtain ⟨T,η,A,M,θ,t,p,a,m,q,F⟩ := H ε e
  obtain ⟨d,o,G⟩ := J t p a m q
  obtain ⟨k,i,j,n,U,V,W,w,R,Z⟩ := F d o
  obtain ⟨h,_,_,_,Y⟩ := G U V W
  let D := closest c n
  have Q : period D-1 ≤ n := Nat.sub_le_iff_le_add.mpr (closest_spec c n).1
  obtain ⟨l,_,I,N,_,E₀⟩ := Y (Q.trans w) (central_hit D).hit R
  obtain ⟨m,r,X,S,P⟩ := Z l (I.trans Q) (by linarith only [N,weights_pos c h])
  exact P.not_gt (E₀ m r X S)

/-- A center before an enlarged first-entry threshold suffices.
The mass bound can be set before the collision constants. -/
public theorem early_coverage (s : InfiniteReturns c) (b : 1 ≤ B) (v : 0 < L)
    (H : ∀ C : ℝ, 1 ≤ C → ∃ T η A : ℝ,
      1 ≤ T ∧ 0 < η ∧ 1 < A ∧ ∀ δ : ℝ, 0 < δ →
      ∃ k i j n : ℕ, Shielded c k B ∧ Revisit c k i j T η δ ∧
        A*‖dyn c i‖ ≤ ‖dyn c j‖ ∧ n ≤ k ∧ weights c k*proximity c n ≤ L*‖critical k c‖^2 ∧
        ∀ m < n, C*‖critical k c‖ < ‖critical m c‖) : Ample c := by
  by_contra f
  obtain ⟨ε,C,e,u,J⟩ := before_centers s f b v
  obtain ⟨T,η,A,t,p,a,F⟩ := H (2*C) (by linarith only [u])
  obtain ⟨d,o,G⟩ := J t p a
  obtain ⟨k,i,j,n,U,V,W,w,R,Z⟩ := F d o
  exact R.not_gt (G U V W w w Z
    (le_add_of_nonneg_right (mul_pos e (weights_pos c k)).le))

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

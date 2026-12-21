module

public import MandelbrotArea.RimReturnPlaneSwitchDistance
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

import Mathlib.Analysis.Complex.Liouville
/-!
# Initial omissions forced by a quiet final segment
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

namespace Clear
namespace Response
open Clear.Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}
variable {A₀ : Finset ℂ} {I₁ : Finset ℕ}

variable {Z Y₀ : ℕ → ℂ}

namespace Suffix
open Gap.ContactsAtScale
variable {β τ₀ : ℝ} {y₀ : ℂ} {G₁ : ℂ → ℂ}

/-- No return of the required size and strength between the starting
index and the last point. The last point itself is not tested. -/
@[expose] public def Quiet (c : ℂ) (k j : ℕ) (A η : ℝ) : Prop :=
  ∀ i, j ≤ i → i < k → ‖critical i c‖ ≤ A*‖critical k c‖ → ‖dyn c (i+1)‖ < η

/-- A quiet final segment at a strong endpoint rules out all earlier
visits of the corresponding length. Neither coverage nor a limiting
argument enters this implication. -/
public theorem initial (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < β) :
    ∃ A η : ℝ, 1 ≤ A ∧ 0 < η ∧ ∀ {c : ℂ} {k j : ℕ},
      InfiniteReturns c → Shielded c k B → β ≤ ‖dyn c (k+1)‖ →
      Quiet c k j A η → ∀ m < k-j, T*‖critical k c‖ < ‖critical m c‖ := by
  obtain ⟨A,δ,a,d,H⟩ := Sweep.split b t
  refine ⟨A,δ*β,a,mul_pos d p,?_⟩
  intro c k j s U Y Q m V
  by_contra! W
  obtain ⟨l,u,i,P⟩ := H s U (V.trans_le (Nat.sub_le ..)) W
  have I := P.time
  have J := P.prior
  exact (Q i (by omega) (by omega) P.late).not_ge
    ((mul_le_mul_of_nonneg_left Y d.le).trans P.lower)

/-- Omission on the short initial segment gives an arbitrarily
wide inverse over the endpoint. -/
public theorem backward (b : 1 ≤ B) (t : 0 < T) (p : 0 < β) :
    ∃ A η : ℝ, 1 ≤ A ∧ 0 < η ∧ ∀ {c : ℂ} {k j : ℕ},
      InfiniteReturns c → Shielded c k B → β ≤ ‖dyn c (k+1)‖ →
      Quiet c k j A η → ∀ i, j ≤ i → i ≤ k →
      Backward.Inverse c (critical k c) (critical i c) (k-i) (T*‖critical k c‖) := by
  obtain ⟨A,η,a,d,H⟩ := initial b (show 1 ≤ T+1 by linarith only [t]) p
  refine ⟨A,η,a,d,?_⟩
  intro c k j s U Y Q i I J
  by_contra h
  have h' : ¬ Backward.Inverse c (critical k c) (critical (k-(k-i)) c)
      (k-i) (T*‖critical k c‖) := by rwa [Nat.sub_sub_self J]
  obtain ⟨m,l,g,v,V⟩ := ContactsAtScale.first (mul_pos t (norm_pos_iff.mpr (s.no_center k)))
    (Nat.sub_le k i) h'
  have D := dist_triangle (critical m c) (critical k c) 0
  rw [dist_zero_right,dist_zero_right] at D
  linarith only [H s U Y Q m (by omega),V.interior,D]
end Suffix
end Response
end Clear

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

module

public import MandelbrotArea.RimReturnPlaneFlightSeparate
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
# Separating inverse branches on an arbitrary family of time ranges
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
variable {eligible : ℂ → ℝ → ℕ → Prop} {allowed : ℕ → ℕ → Prop}

/-- The condition needed by the fixed point argument. -/
public structure Separated (c : ℂ) (eligible : ℂ → ℝ → ℕ → Prop) (allowed : ℕ → ℕ → Prop) : Prop where
  zero : ∀ k, allowed k 0
  apart : ∀ {K d : ℝ} {o : ℂ}, 0 < K → 0 < d → d ≤ ‖o‖ →
    ∃ ε : ℝ, 0 < ε ∧ ∀ {k m n : ℕ} {G H : ℂ → ℂ}, eligible o d k →
      allowed k n → allowed k m → Family G K → Family H K →
      Branch c (critical k c) o d n G → Branch c (critical k c) o d m H →
      Close G H ε → n = m ∧ EqOn G H (closedBall 0 (1/2))

public theorem initial (s : InfiniteReturns c) (B : ℝ) :
    Separated c (fun _ _ k ↦ Shielded c k B) (fun k n ↦ n ≤ k) := by
  refine ⟨fun k ↦ Nat.zero_le k,?_⟩
  intro K d o i p w
  obtain ⟨ε,a,F⟩ := separate (B:=B) s i p w
  exact ⟨ε,a,fun W l t ↦ F W (l.trans (Nat.le_add_left _ _)) (t.trans (Nat.le_add_left _ _))⟩

/-- Once near-identity iterates are excluded for every duration, no
restriction on the two time indices is needed. -/
@[expose] public def NoFlat (c : ℂ) (eligible : ℂ → ℝ → ℕ → Prop) :=
  ∀ {d : ℝ} {o : ℂ}, 0 < d → d ≤ ‖o‖ → ∃ η : ℝ, 0 < η ∧
    ∀ {k l : ℕ}, eligible o d k → 0 < l →
      ¬WideFlat.DiskAt c (critical k c*o) l (d/‖o‖*‖critical k c*o‖) η

public theorem unlimited (s : InfiniteReturns c) (h : NoFlat c eligible) :
    Separated c eligible (fun _ _ ↦ True) := by
  refine ⟨fun _ ↦ trivial,?_⟩
  intro K d o i p w
  obtain ⟨a,t,H₀⟩ := h p w
  let η := min a (1/2)
  have q : 0 < η := by unfold η; positivity
  have y : η ≤ 1/2 := min_le_right _ _
  refine ⟨η/(64*K),by positivity,?_⟩
  intro k m n G H W _ _ g g' T T' V
  have u := s.no_center k
  have e {l : ℕ} (l₀ : 0 < l)
      (f : WideFlat.DiskAt c (critical k c*o) l (d/‖o‖*‖critical k c*o‖) η) : False :=
    H₀ W l₀ (fun z m ↦ (f z m).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))
  rcases lt_trichotomy n m with l|rfl|l
  · exact (e (l:=m-n) (by omega) (flat u p w g' l.le T' T q y V)).elim
  · exact ⟨rfl,coincidence u p g T T' q y V.symm⟩
  exact (e (l:=n-m) (by omega) (flat u p w g l.le T T' q y V.symm)).elim

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

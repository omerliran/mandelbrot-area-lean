module

public import MandelbrotArea.RimReturnPlaneRootAppend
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
# Simultaneous prediction of the central entrance time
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
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}
open Rescaling.Span
namespace Twin

/-- A near encounter predicts an exact first entry time, even if the
known part of the orbit ends earlier. -/
public lemma DeepHit.predict (h : DeepHit c z n t) :
    EntryAt c z (2*t) n := by
  refine ⟨h.small.trans_lt (by linarith only [h.positive]),?_⟩
  intro i l
  linarith only [h.clear i l,h.positive]

/-- All near encounters during a single excursion, with preimages
of any depths, must give the very same time of first entrance. -/
public theorem synchronization :
    ∃ d : ℝ, 0 < d ∧ ∀ {c z : ℂ} {n : ℕ} {R : ℝ},
      c ∉ attracting → 0 < R → Backward.Clear c z n R →
      ∃ m : ℕ, n ≤ m ∧ ∀ {x : ℂ} {i j : ℕ}, i ≤ n → 0 < j →
        (quad c)^[j] x = 0 → Backward.Clear c x j R →
        4*‖mulAt c x j‖*dist ((quad c)^[i] z) x < d*R →
        i+j = m ∧ DeepHit c z m (d*R) ∧
          ‖mulAt c z m‖ ≤ 2*‖mulAt c x j‖*‖mulAt c z i‖ := by
  obtain ⟨d,p,b,H⟩ := append
  refine ⟨d,p,?_⟩
  intro c z n R s q h
  have A {x : ℂ} {i j : ℕ} (l : i ≤ n) (k : 0 < j)
      (w : (quad c)^[j] x = 0) (W : Backward.Clear c x j R)
      (f : 4*‖mulAt c x j‖*dist ((quad c)^[i] z) x < d*R) :=
    H (no_short_of_out s _) q k w W (z:=z) (n:=i) (fun a u ↦ h a (u.trans_le l)) f
  by_cases E : ∃ m, EntryAt c z (2*(d*R)) m
  · obtain ⟨m,M⟩ := E
    have v : 2*(d*R) ≤ R := by
      linarith only [q,mul_le_mul_of_nonneg_right b q.le]
    have y : n ≤ m := le_of_not_gt fun a ↦ M.1.not_ge (v.trans (h _ a))
    refine ⟨m,y,?_⟩
    intro x i j l k w W f
    obtain ⟨B,L⟩ := A l k w W f
    have t := B.predict.unique M
    rw [← t]
    exact ⟨Nat.add_comm _ _,B,L⟩
  refine ⟨n,le_rfl,?_⟩
  intro x i j l k w W f
  exact (E ⟨_,(A l k w W f).1.predict⟩).elim
end Twin
end Bridge

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

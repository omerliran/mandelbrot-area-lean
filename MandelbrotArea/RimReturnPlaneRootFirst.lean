module

public import MandelbrotArea.RimReturnPlaneRootDisk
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
# Disjoint first entry times from precritical disk extensions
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

/-- Two visits to the central disk must be farther apart than the
entire sampling period. The orbit can start anywhere. -/
public theorem central_gap (H : Extension.Base c k R) (q : ‖z‖ < R/8)
    (a : 0 < n) (e : n ≤ k+1) : R/2 ≤ ‖(quad c)^[n] z‖ := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  have P : quad c z ∈ closedBall c (R^2/4/16) := by
    rw [mem_closedBall,quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) q.le 2]
  have V := H.clear.orbit (show i ≤ k by omega) P
  rw [dist_comm,dist_eq_norm] at V
  rw [iterate_succ_apply]
  linarith only [V,H.earlier i (by omega),norm_sub_norm_le (critical i c) ((quad c)^[i] (quad c z))]

/-- The first visit to a disk of radius d, at a positive or zero time. -/
@[expose] public def EntryAt (c z : ℂ) (d : ℝ) (m : ℕ) :=
  ‖(quad c)^[m] z‖ < d ∧ ∀ i < m, d ≤ ‖(quad c)^[i] z‖

public lemma EntryAt.unique (H : EntryAt c z d m) (E : EntryAt c z d n) : m = n :=
  le_antisymm (le_of_not_gt fun t ↦ E.1.not_ge (H.2 _ t))
    (le_of_not_gt fun t ↦ H.1.not_ge (E.2 _ t))

/-- A bounded final extension of an orbit with clearance enters the
central disk for the first time exactly at the landing. -/
public lemma entry_at (H : Extension.Base c k R) (r : d ≤ R/8) (p : d ≤ α*‖u‖)
    (a : Continuation.Avoid c u z n α) (j₀ : j ≤ k+1)
    (g : ‖(quad c)^[j] ((quad c)^[n] z)‖ < d) : EntryAt c z d (j+n) := by
  rw [← iterate_add_apply] at g
  refine ⟨g,?_⟩
  intro i l
  rcases lt_or_ge i n with t|t
  · exact p.trans (a i t)
  by_contra! E
  have Z := central_gap H (E.trans_le r) (by omega : 0 < j+n-i) (by omega)
  rw [← iterate_add_apply,Nat.sub_add_cancel l.le] at Z
  linarith only [Z,g,r,H.pos]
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

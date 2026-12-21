module

public import MandelbrotArea.RimReturnPlaneRootLocal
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
# Derivative energy of visits to any disk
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

/-- Restricting to a suffix preserves the full common central disk. -/
public lemma DeepHit.tail (h : DeepHit c z n t) (l : i < n) :
    DeepHit c ((quad c)^[i] z) (n-i) t := by
  obtain ⟨g,G,m⟩ := h.inverse
  refine ⟨h.positive,?_,?_,?_⟩
  · intro j u
    rw [← iterate_add_apply]
    exact h.clear _ (by omega)
  · rw [← iterate_add_apply,Nat.sub_add_cancel l.le]
    exact h.small
  rw [← iterate_add_apply,Nat.sub_add_cancel l.le]
  exact ⟨_,G.suffix l,by rw [comp_apply,m]⟩

/-- A localized sum for all preceding derivative prefixes, with no
proximity assumption between the observed ball and the landing. -/
public theorem DeepHit.orbit_sum (h : DeepHit c z n t)
    (r : 0 < R) (m : 1 < I.card)
    (w : ∀ i ∈ I, i < n ∧ dist ((quad c)^[i] z) x ≤ R) :
    (∑ i ∈ I, ‖mulAt c z i‖^2) * (t/4)^2 ≤ (3*R)^2*‖mulAt c z n‖^2 := by
  let W i := ‖mulAt c ((quad c)^[i] z) (n-i)‖⁻¹
  have H := local_sum (I:=I) (N:=fun i ↦ n-i) (Z:=fun i ↦ (quad c)^[i] z)
    r (fun i l ↦ h.tail (w _ l).1) (fun _ l ↦ (w _ l).2)
    (by
      intro i a j b k e
      have := (w _ a).1
      have := (w _ b).1
      omega) m
  apply le_trans _ (mul_le_mul_of_nonneg_right H (sq_nonneg _))
  rw [mul_right_comm _ ((t/4)^2)]
  apply le_of_eq
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i u
  have y := (w i u).1
  obtain ⟨g,G,v⟩ := (h.tail y).inverse
  have p := (cover_disk G v le_rfl).1
  have E := NeutralCycle.weight_add c z (n-i) i
  rw [Nat.sub_add_cancel y.le] at E
  rw [E,norm_mul,← mul_pow]
  change ‖mulAt c z i‖^2 = (W i * (‖mulAt c ((quad c)^[i] z) (n-i)‖ * ‖mulAt c z i‖))^2
  unfold W
  rw [inv_mul_cancel_left₀ p.ne']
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

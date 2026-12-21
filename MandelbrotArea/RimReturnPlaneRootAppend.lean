module

public import MandelbrotArea.RimReturnPlaneRootRate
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
# Local energy for visits before a precritical landing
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

/-- Extend past any sufficiently close precritical visit. The final
orbit has the common entrance disk and a controlled derivative. -/
public theorem append :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/8 ∧ ∀ {c x z : ℂ} {j n : ℕ} {R : ℝ},
      NoShort c (j+n) → 0 < R → 0 < j →
      (quad c)^[j] x = 0 → Backward.Clear c x j R → Backward.Clear c z n R →
      4*‖mulAt c x j‖*dist ((quad c)^[n] z) x < d*R →
      DeepHit c z (j+n) (d*R) ∧
      ‖mulAt c z (j+n)‖ ≤ 2*‖mulAt c x j‖*‖mulAt c z n‖ := by
  obtain ⟨d,p,b,H⟩ := deep
  refine ⟨d,p,b,?_⟩
  intro c x z j n R s q m E a u w
  have v := mul_pos p q
  obtain ⟨g,h,e⟩ := H (z:=x) (s.weaken (Nat.le_add_right j n)) q m
    (fun i t ↦ (half_le_self q.le).trans (a i t)) (by rw [E,norm_zero]; exact v.le)
  rw [E] at h e
  obtain ⟨Y,f,U⟩ := near_zero h e v a w
  have J : Backward.Clear c z (j+n) (R/2) := by
    intro i k
    rcases lt_or_ge i n with l|l
    · exact (half_le_self q.le).trans (u i l)
    have F := U (i-n) (by omega)
    rwa [← iterate_add_apply,Nat.sub_add_cancel l] at F
  have Q : ‖(quad c)^[j+n] z‖ ≤ d*R := by rw [iterate_add_apply]; exact Y.le
  refine ⟨⟨v,fun i l ↦ le_trans ?_ (J i l),Q,H s q (by omega) J Q⟩,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right b q.le]
  rw [NeutralCycle.weight_add,norm_mul]
  exact mul_le_mul_of_nonneg_right (near_rate h e v Y f) (norm_nonneg _)

/-- Cost over any observation ball, including balls far from either
landing. The final multiplier costs just one power before squaring. -/
public theorem visit_energy :
    ∃ d : ℝ, 0 < d ∧ ∀ {c x z y : ℂ} {j n : ℕ} {R r : ℝ} {I : Finset ℕ},
      NoShort c (j+n) → 0 < R → 0 < j →
      (quad c)^[j] x = 0 → Backward.Clear c x j R → Backward.Clear c z n R →
      4*‖mulAt c x j‖*dist ((quad c)^[n] z) x < d*R →
      0 < r → 1 < I.card → (∀ i ∈ I, i < j+n ∧ dist ((quad c)^[i] z) y ≤ r) →
      (∑ i ∈ I, ‖mulAt c z i‖^2)*(d*R)^2 ≤
        (24*r*‖mulAt c x j‖*‖mulAt c z n‖)^2 := by
  obtain ⟨d,p,_,H⟩ := append
  refine ⟨d,p,?_⟩
  intro c x z y j n R r I s q m E a b w r₀ N J
  obtain ⟨F,G⟩ := H s q m E a b w
  linarith only [F.orbit_sum r₀ N J,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) G 2) (sq_nonneg r)]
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

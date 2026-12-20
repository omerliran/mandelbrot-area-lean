module

public import MandelbrotArea.RimReturnPlaneLagRotation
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
# An affine limit with large displacements must be a translation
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
namespace ExpansionGap
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

open Bridge
variable {σ₀ J₁ I₀ : ι → ℕ}

open Gap.Rotor Gap.RigidReturn.Extension
variable {ζ₁ κ₁ : ℝ} {q : ℕ} {𝒜 : ℕ → ℝ}

variable {C₁ : ι → ℂ} {a₁ D₁ : ι → ℝ} {L₀' : Ultrafilter ι}

/-- The affine approximation is used on every fixed bounded set.
No common domain for all iterates of the approximating maps is needed. -/
public lemma near_affine (p : 0 < α) (h : Tendsto a₁ l (𝓝 0))
    (u : Tendsto C₁ l (𝓝 a)) (s : Tendsto (fun i ↦ Y i 0) l (𝓝 x))
    (E : ∀ᶠ i in l, ∀ w : ℂ, 16*a₁ i*‖w‖ < α →
      α*‖Y i w-(Y i 0+C₁ i*w)‖ ≤ 256*a₁ i*‖w‖^2)
    (V : Tendsto P₀ l (𝓝 w)) (m : ℕ) :
    Tendsto (fun i ↦ (Y i)^[m] (P₀ i)) l (𝓝 ((fun z ↦ x+a*z)^[m] w)) := by
  induction m with
  | zero => exact V
  | succ m ih =>
    simp only [iterate_succ_apply']
    have g := (h.const_mul 16).mul ih.norm
    rw [mul_zero,zero_mul] at g
    have R := ((h.const_mul 256).mul (ih.norm.pow 2)).div_const α
    rw [mul_zero,zero_mul,zero_div] at R
    have b : Tendsto (fun i ↦ Y i ((Y i)^[m] (P₀ i)) -
        (Y i 0+C₁ i*((Y i)^[m] (P₀ i)))) l (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ R
      filter_upwards [E,g.eventually (gt_mem_nhds p)] with i A q
      rw [le_div_iff₀ p,mul_comm]
      exact A _ q
    simpa only [sub_add_cancel,zero_add] using b.add (s.add (u.mul ih))

public theorem affine_limit (L : Ultrafilter ι) (p : 0 < α) (e : 0 < δ)
    (h : Tendsto a₁ (L:Filter ι) (𝓝 0)) (u : Tendsto C₁ (L:Filter ι) (𝓝 a))
    (s : Tendsto (fun i ↦ Y i 0) (L:Filter ι) (𝓝 x))
    (A : ‖a‖ = 1)
    (E : ∀ᶠ i in (L:Filter ι), ∀ w : ℂ, 16*a₁ i*‖w‖ < α →
      α*‖Y i w-(Y i 0+C₁ i*w)‖ ≤ 256*a₁ i*‖w‖^2)
    (D : ∀ j : ℕ, 0 < j → ∀ᶠ i in (L:Filter ι),
      ∃ w : ℂ, ‖w‖ ≤ 1 ∧ δ < dist ((Y i)^[j] w) w) :
    a = 1 ∧ δ ≤ ‖x‖ := by
  apply affine_shift A e
  intro j q
  have B (i : ι) : ∃ w : ℂ, ‖w‖ ≤ 1 ∧
      ((∃ v : ℂ, ‖v‖ ≤ 1 ∧ δ < dist ((Y i)^[j] v) v) → δ < dist ((Y i)^[j] w) w) := by
    by_cases W : ∃ v : ℂ, ‖v‖ ≤ 1 ∧ δ < dist ((Y i)^[j] v) v
    · obtain ⟨v,b,r⟩ := W; exact ⟨v,b,fun _ ↦ r⟩
    exact ⟨0,by simp,fun d ↦ (W d).elim⟩
  choose Z b f using B
  obtain ⟨w,t⟩ := Univalent.cluster L Z b
  refine ⟨w,le_of_tendsto' t.norm b,?_⟩
  apply ge_of_tendsto ((near_affine p h u s E t j).dist t)
  exact (D j q).mono fun i W ↦ (f i W).le

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

module

public import MandelbrotArea.RimReturnPlaneDuoSubsequent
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
# A delay for any return near a single strong visit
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
variable {l₁ l₂ i₁ i₂ j₁ j₂ : ℕ} {Z : Set ℂ} {C₀ C₁ : ℝ}

namespace Revisit

/-- Uniform spacing without a predecessor separation, an interior
time condition, or a derivative assumption at the second visit. -/
public theorem spacing (b : 1 ≤ B) (t : 1 ≤ T) (a : 1 ≤ A) (e : 0 < η) :
    ∃ N : ℕ, 0 < N ∧ ∀ {c : ℂ} {i j k : ℕ} {r R δ ε w : ℝ},
      Source c k r R A B δ → Revisit c k i j T η ε →
      0 < w → w ≤ 1 → w ≤ η/(16*T*A) → 0 < ε →
      16*((1+8*T/w)^N*ε) ≤ w → k < i+N*(j-i) := by
  obtain ⟨N,W⟩ := subsequent_count b t a e
  have y := one_pos.trans_le t
  have p := one_pos.trans_le a
  refine ⟨N+1,by omega,?_⟩
  intro c i j k r R δ ε w Ω H q z u f v
  by_contra! h
  let G := fun x : ℕ ↦ i+(x+1)*(j-i)
  have s := Nat.sub_pos_of_lt H.first
  have I : Injective G := by
    intro x x' l
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right s (Nat.add_left_cancel l))
  have F := W (I:=(Finset.range (N+1)).image G) Ω H.strong H.bounded (by
    intro n l
    obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp l
    have o : x+1 ≤ N+1 := Finset.mem_range.mp m
    refine ⟨Nat.lt_add_of_pos_right (by positivity),
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ o) i).trans h,?_⟩
    have a₀ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (show 1 ≤ 1+8*T/w by
        exact le_add_of_nonneg_right (by positivity)) o) f.le
    refine (repeat_gap (m:=x+1) Ω t q u H f
      ((mul_le_mul_of_nonneg_left a₀ (by norm_num : (0:ℝ) ≤ 16)).trans v)).trans
      (le_min (by linarith only [a₀,v,z]) ?_)
    rw [show η/(128*T*A) = (η/(16*T*A))/8 by ring]
    linarith only [a₀,v,u,q])
  rw [Finset.card_image_of_injective _ I,Finset.card_range] at F
  omega

end Revisit

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

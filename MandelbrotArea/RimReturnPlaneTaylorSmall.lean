module

public import MandelbrotArea.RimReturnPlaneTaylorVelocity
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
# Vanishing of the relative differential for collisions at bounded moment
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
namespace Punctured
variable {D₀ E₁ E₂ : Set ℂ} {y₀ : ℂ} {N₀ : ℕ}
namespace Moment
variable {A₀ A₁ : ℝ} {β₀ : ℕ → ℂ} {β₂ : Fin (N+1) → ℂ}
open FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
variable {g₀ g₁ : ℕ → ℂ}
@[expose] public def size (A K : ℝ) := 12288*A*K+(2+A)

public lemma size_positive (t : 1 ≤ A) (p : 1 ≤ K) : 0 < size A K := by
  have a := one_pos.trans_le t
  have y := one_pos.trans_le p
  unfold size
  positivity

public lemma size_le (t : 1 ≤ A) (P : High.energy c k (N+1) ≤ K) :
    allowance c k A N ≤ size A K := by
  have a := one_pos.trans_le t
  exact add_le_add (mul_le_mul_of_nonneg_left P (by positivity)) le_rfl

public theorem small (s : InfiniteReturns c) (v : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ A) (u : 0 < δ) (N : ℕ) (k₀ : 1 ≤ K) (m : 1 ≤ M) (j₀ : 0 < ε) :
    ∃ r θ : ℝ, 0 < r ∧ 0 < θ ∧
    ∀ {k i j : ℕ} {a : ℂ} {β₀ : ℕ → ℂ} {x y : ℝ}, ‖critical k c‖ < r →
      Source c k x y A B δ → High.energy c k (N+1) ≤ K →
      i ≤ k → j ≤ k → Chain c k β₀ →
      fraction c i j ≤ θ → velocity c i - velocity c j = a*rate c k → ‖a‖ ≤ θ →
      ∀ z, TestedOn c k M z → ‖response c k i j a β₀ z‖ ≤ ε := by
  have g := size_positive t k₀
  let d := ε/(3*size A K)
  have p : 0 < d := by unfold d; positivity
  obtain ⟨r,C,q,w,E⟩ := velocity_estimate s v b A u N m p
  let l := ε/(2*C)
  have y : 0 < l := by unfold l; positivity
  let θ := min (1/2) (min (l^2) l)
  have a₀ : θ ≤ 1/2 := min_le_left _ _
  have i₀ : θ ≤ l^2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₀ : θ ≤ l := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r,θ,q,by unfold θ; positivity,?_⟩
  intro k i j a β₀ x y₀ h Ω T v₀ U Q L W H z Z
  apply (E h Ω v₀ U Q (L.trans a₀) W z Z).trans
  apply max_le
  · have R : Real.sqrt (fraction c i j) ≤ l :=
      (Real.sqrt_le_iff).mpr ⟨y.le,L.trans i₀⟩
    calc
      _ ≤ C*(l+l) := mul_le_mul_of_nonneg_left (add_le_add R (H.trans h₀)) w.le
      _ = ε := by unfold l;field_simp;ring
  have R : (2+‖a‖)*allowance c k A N ≤ 3*size A K := by
    calc
      _ ≤ (2+‖a‖)*size A K := mul_le_mul_of_nonneg_left (size_le t T) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [H,a₀]) g.le
  exact (mul_le_mul_of_nonneg_left R p.le).trans_eq (div_mul_cancel₀ ε (by positivity))

end Moment

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

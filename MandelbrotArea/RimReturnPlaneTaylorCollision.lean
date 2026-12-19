module

public import MandelbrotArea.RimReturnPlaneTaylorSmall
public import MandelbrotArea.RimReturnPlaneTaylorCircle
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
# Relative motion at an isolated collision of orbit values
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
/-- On a shielded scale with a bounded moment, an isolated close pair
of visits cannot have a small parameter velocity difference relative to
the logarithmic derivative of the terminal product. -/
public theorem collision (s : InfiniteReturns c) (v : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (p : 0 < σ) (u : 0 < δ) (w : 0 < η) (N : ℕ) (k₀ : 1 ≤ K) :
    ∃ r θ : ℝ, 0 < r ∧ 0 < θ ∧
    ∀ {k i j : ℕ}, ‖critical k c‖ < r → Shielded c k B →
      δ ≤ ‖dyn c (k+1)‖ → High.energy c k (N+1) ≤ K →
      i < j → j ≤ k → η ≤ ‖dyn c (j+1)‖ → Single c k i j σ →
      ‖point c k i‖ ≤ T → ‖point c k j‖ ≤ T → fraction c i j ≤ θ →
      ∀ a : ℂ, velocity c i - velocity c j = a*rate c k → θ < ‖a‖ := by
  obtain ⟨M,m,H⟩ := circle b t p
  obtain ⟨A,d,F⟩ := FlightWindow.source b
  have G := one_pos.trans_le d
  have U := one_pos.trans_le t
  have D := majorant_pos N m
  have I := size_positive d k₀
  let ε := η/(8*A*T^3)/(4*σ)
  have l : 0 < ε := by unfold ε; positivity
  obtain ⟨r,q,Y,Q,E⟩ := small s v b d u N k₀ m l
  let θ := min q (ε/(majorant N M*size A K))
  have L : θ ≤ q := min_le_left _ _
  have J : θ*(majorant N M*size A K) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨r,θ,Y,by unfold θ; positivity,?_⟩
  intro k i j h W t₀ e o g n z x y f a V
  by_contra! R
  have Ω := F s W t₀
  obtain ⟨β,q₀⟩ := QuadTransfer.construct (s.nonzero (k+1))
  have P := E h Ω e (o.le.trans g) g q₀ (f.trans L) V (R.trans L)
  obtain ⟨d₀,a₀,a₁,b₀⟩ := H s W z.1 x
  have C := circle_charge Ω q₀ o z a₀ a₁ m b₀ P N
  have B₀ := charge_lower Ω (o.le.trans g) n t x y
  have Z : ‖a‖*(majorant N M*allowance c k A N) ≤ ε := by
    apply le_trans _ J
    calc
      _ ≤ ‖a‖*(majorant N M*size A K) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (size_le d e) D.le) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right R (by positivity)
  have i : 4*σ*ε = η/(8*A*T^3) := mul_div_cancel₀ _ (by positivity)
  linarith only [B₀,C,mul_le_mul_of_nonneg_left Z a₀.le,
    mul_lt_mul_of_pos_right a₁ l,i,mul_pos p l]

public theorem speed (s : InfiniteReturns c) (v : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (p : 0 < σ) (u : 0 < δ) (w : 0 < η) (N : ℕ) (k₀ : 1 ≤ K) :
    ∃ r θ : ℝ, 0 < r ∧ 0 < θ ∧
    ∀ {k i j : ℕ}, ‖critical k c‖ < r → Shielded c k B →
      δ ≤ ‖dyn c (k+1)‖ → High.energy c k (N+1) ≤ K →
      i < j → j ≤ k → η ≤ ‖dyn c (j+1)‖ → Single c k i j σ →
      ‖point c k i‖ ≤ T → ‖point c k j‖ ≤ T → fraction c i j ≤ θ →
      θ*‖rate c k‖ ≤ ‖velocity c i - velocity c j‖ ∧
      velocity c i ≠ velocity c j := by
  obtain ⟨r,θ,g,j₀,V⟩ := collision s v b t p u w N k₀
  refine ⟨r,θ,g,j₀,?_⟩
  intro k i j h W t₀ e o m n z x y f
  have F := V h W t₀ e o m n z x y f
  constructor
  · by_cases q : rate c k = 0
    · rw [q,norm_zero,mul_zero]
      exact norm_nonneg _
    have U := F ((velocity c i-velocity c j)/rate c k) (div_mul_cancel₀ _ q).symm
    rw [norm_div,lt_div_iff₀ (norm_pos_iff.mpr q)] at U
    exact U.le
  intro l
  have d := F 0 (by rw [l,sub_self,zero_mul])
  rw [norm_zero] at d
  exact j₀.not_ge d.le

end Moment

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

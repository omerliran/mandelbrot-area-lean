module

public import MandelbrotArea.RimReturnPlaneSeparatorRoom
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
# Separation at every earlier landing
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
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span
open Punctures.Contacts

open Gap.ContactsAtScale

/-- A single pullback gives both boundedness and separation,
including separation at every time strictly before landing. -/
public theorem alive (s : InfiniteReturns c)
    (H : ContactsAtScale.Hit c k m R g v) (l : i+1 = k-m)
    (p : 0 < δ) (o : δ ≤ 1-‖v‖) (a : 1 ≤ L) (t : R ≤ L*‖critical k c‖)
    (d : dist z (critical i c) < min 1 ((1/(128*L))*δ^2/192)*‖critical i c‖) :
    ‖(quad c)^[m+1] z/critical k c‖ ≤ 2 ∧
      ∀ j ≤ m+1, (quad c)^[j] z ≠ 0 := by
  let σ := 1/(128*L)
  have b := one_pos.trans_le a
  have p₀ := norm_pos_iff.mpr (s.no_center k)
  have q : 0 < σ := by unfold σ; positivity
  have h : σ ≤ 1/128 := by
    unfold σ
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [a])
  obtain ⟨n,w,u,y,W⟩ := room s H l p o q h d
  have J : (quad c)^[m+1] z = critical k c+(R:ℂ)*w := by
    rw [iterate_succ_apply,← W,H.chart.solves w u]
  have Q : ‖(R:ℂ)*w‖ < ‖critical k c‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg H.chart.pos.le]
    apply (mul_lt_mul_of_pos_left y H.chart.pos).trans_le
    apply (mul_le_mul_of_nonneg_right t q.le).trans
    unfold σ
    field_simp
    linarith only [p₀]
  refine ⟨?_,?_⟩
  · rw [J,norm_div,div_le_iff₀ p₀]
    exact (norm_add_le ..).trans (by linarith only [Q])
  intro j e D
  rcases j with _|j
  · exact n D
  rcases (Nat.le_of_succ_le_succ e).eq_or_lt with rfl|f
  · rw [J,add_eq_zero_iff_eq_neg] at D
    exact Q.ne (by simpa only [norm_neg] using (congrArg norm D).symm)
  apply prefix_omits H.chart f
  rw [iterate_succ_apply,← W] at D
  exact ⟨w,u,by rw [comp_apply,iterate_succ_apply',D,quad];ring⟩

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

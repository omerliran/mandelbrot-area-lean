module

public import MandelbrotArea.RimReturnPlaneSeparatorForward
public import MandelbrotArea.RimReturnGapSubperiodReflect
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
# A short inverse forces an early visit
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
open Gap.Rotor Sweep.NearlyNeutral
namespace WeakReturn
variable {Q h j₀ : ℕ} {W₁ : ι → ℂ} {κ₁ : ℝ}

/-- If a short pullback to a small orbit value cannot reach zero near
its starting point, there is a visit of comparable size within the lag. -/
public lemma preceding (t : 1 ≤ T) (p : 0 < d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {i j : ℕ} {r : ℝ}, 0 < r → i < j →
      ‖critical i c‖ ≤ T*r → ‖critical j c‖ ≤ T*r →
      (∀ x, (quad c)^[j-i] x = 0 → d*r ≤ dist x (critical i c)) →
      ∃ m < j-i, ‖critical m c‖ ≤ C*r := by
  have u := one_pos.trans_le t
  let a := min (1/8) (d/(16*T))
  have o : 0 < a := by unfold a;positivity
  have a₀ : a ≤ 1/8 := min_le_left ..
  have a₁ : a*(16*T) ≤ d := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨T/a+T,le_add_of_nonneg_of_le (by positivity) t,?_⟩
  intro c i j r e l I J Y
  let R := T/a*r
  have r₀ : 0 < R := by unfold R;positivity
  have U : (quad c)^[j-i] (critical i c) = critical j c := by
    rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l.le,← critical_eq]
  by_contra! H
  obtain ⟨g,V,W⟩ := land r₀ U (by
    intro m h
    have A := dist_triangle (critical m c) (critical j c) 0
    rw [dist_zero_right,dist_zero_right] at A
    unfold R
    linarith only [J,H m h,A])
  have S : ‖deriv g 0‖ ≤ 4*‖critical i c‖ := by
    by_contra! F
    have A : (0:ℂ) ∈ ball (g 0) (‖deriv g 0‖/4) := by
      rw [mem_ball,dist_zero_left,W]
      linarith only [F]
    obtain ⟨x,X,D⟩ := koebe_quarter V.ana V.inj A
    have Q : mulAt c (g x) (j-i) ≠ 0 := by
      intro b
      have f := V.slope X
      rw [b,norm_zero,zero_mul] at f
      exact r₀.ne f
    exact point_nonzero Q 0 (Nat.sub_pos_of_lt l) D
  let z := -critical j c/(R:ℂ)
  have L : ‖z‖ ≤ a := by
    unfold z
    rw [norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg r₀.le,div_le_iff₀ r₀]
    unfold R
    rwa [← mul_assoc,mul_div_cancel₀ _ o.ne']
  have h : ‖z‖ < 1 := by linarith only [a₀,L]
  have E := V.solves z (mem_ball_zero_iff.mpr h)
  have E₀ : (R:ℂ) ≠ 0 := by exact_mod_cast r₀.ne'
  rw [show (R:ℂ)*z = -critical j c from mul_div_cancel₀ _ E₀,add_neg_cancel] at E
  have G := Univalent.growth V.ana V.inj h
  rw [W,le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr h))] at G
  have B : 1/2 ≤ (1-‖z‖)^2 := by nlinarith only [a₀,L]
  have X := Y _ E
  rw [dist_eq_norm] at X
  linarith only [G,mul_le_mul_of_nonneg_left B (norm_nonneg (g z-critical i c)),
    mul_le_mul_of_nonneg_left L (norm_nonneg (deriv g 0)),
    mul_le_mul_of_nonneg_right S o.le,mul_le_mul_of_nonneg_right I o.le,
    mul_le_mul_of_nonneg_right a₁ e.le,X,mul_pos p e]

end WeakReturn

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

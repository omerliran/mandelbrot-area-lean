module

public import MandelbrotArea.QuadWindowStep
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
# A uniform radius for one more step and a smaller positive moment
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {b' : ℕ → ℂ}
namespace Lift
variable {f g k : ℂ → ℂ} {S : Set ℂ}
open Punctures Prefix
variable {η α ρ : ℝ}
namespace Window
variable {H H' : ↑components}
/-- A one-step estimate that can be applied a prescribed finite number of times.
The allowed input depth depends on the desired output depth. -/
public theorem hop (a : 1 ≤ A) (m : 0 < B) (w : 0 < η) (j : η ≤ 1/2)
    (t : 0 < ρ) (v : ρ < 1) (u : 0 < T) :
    ∃ L : ℝ, 6000 ≤ L ∧ ∀ {c : ℂ} {n : ℕ}, 0 < n →
      Scale c n ‖critical n c‖ A → Contacts.Deep c n L → reserve c n (4*η) ≤ B →
      ∃ f : ℂ → ℂ, Sheet (model n)
        {x | Contacts.Deep x n T ∧ reserve x n (4*(η/8)) ≤ B}
        c (ρ*‖model n c‖) f := by
  let K := max (2*A) (A/(1-ρ))
  have b := sub_pos.mpr v
  have e : 0 < η*(1-ρ)/4 := by positivity
  have b₀ : 2*A ≤ K := le_max_left _ _
  have b₁ : A ≤ K*(1-ρ) := (div_le_iff₀ b).mp (le_max_right _ _)
  obtain ⟨L,l,d⟩ := data (K:=K) (by linarith only [b₀,a]) e w j m
  refine ⟨max L (Real.exp (2*T)),l.trans (le_max_left _ _),?_⟩
  intro c n h p y k
  have q := d h p (fun _ ↦ scale p v b₀ b₁) (weaker y (le_max_left _ _)) k
  obtain ⟨g,r⟩ := inverse p q w j t v
  obtain ⟨f,z⟩ := to_sheet p t r
  refine ⟨f,z.analytic,?_,z.left,z.right⟩
  intro x hx
  have l : ‖change c n (f x)‖ ≤ ρ := by
    have m₀ := norm_pos_iff.mpr (state_ne p le_rfl)
    rw [change,z.right x hx,div_sub_one (state_ne p le_rfl),norm_div,← dist_eq_norm,
      div_le_iff₀ m₀]
    exact (mem_ball.mp hx).le
  obtain ⟨d₀,m₁⟩ := keep p (q.scale _ l) w j u (weaker y (le_max_right _ _)) (z.range hx)
  exact ⟨d₀,m₁.trans k⟩

public lemma absolute (u : 1 ≤ A) (v : 1 ≤ A*d)
    (b : d ≤ ‖model n c‖) (l : ‖model n c‖ ≤ A) : Scale c n ‖critical n c‖ A :=
  ⟨u,rfl,l,v.trans (mul_le_mul_of_nonneg_left b (zero_le_one.trans u))⟩

end Window

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer

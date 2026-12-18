module

public import MandelbrotArea.QuadMomentVariable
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
# A relative inverse section with moment exponent inversely proportional to X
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
namespace Moment
variable {β γ L Y : ℝ} {k : ℕ}
public theorem branch (a : 1 ≤ A) (t : 0 < ρ) (v : ρ < 1) :
    ∃ P : ℝ, 6000 ≤ P ∧ ∀ X : ℝ, 3 ≤ X →
    ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → 0 < n → ‖dyn c (n+1)‖ ≤ A →
    Contacts.Deep c n (Real.exp (2*P*X)) →
    Real.exp (P*X)*reserve c n (3*(1/X)) ≤ 1 →
    ∃ g : ℂ → ℂ, Branch c n ρ g := by
  let D := max A 1024
  let K := max (2*D) (D/(1-ρ))
  have b := sub_pos.mpr v
  have i : 1 ≤ D := a.trans (le_max_left _ _)
  have b₀ : 2*D ≤ K := le_max_left _ _
  have b₁ : D ≤ K*(1-ρ) := (div_le_iff₀ b).mp (le_max_right _ _)
  obtain ⟨P,y,h⟩ := variable_data (K:=K) (by linarith only [b₀,i]) v
  refine ⟨P,y,?_⟩
  intro X x c n s m u d z
  have w : 0 < X := by linarith only [x]
  have j : 1/X ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith only [x])
  have l : 6000 ≤ Real.exp (2*P*X) := by
    linarith only [Real.add_one_le_exp (2*P*X),y,
      le_mul_of_one_le_right (show 0 ≤ P by linarith only [y]) (show 1 ≤ X by linarith only [x])]
  have e := Rescaling.Span.Motion.floor s (weaker d (by linarith only [l]))
  have o : 1 ≤ D * ‖model n c‖ := by
    unfold D
    linarith only [e,mul_le_mul_of_nonneg_right (le_max_right A 1024) (norm_nonneg (model n c))]
  have p : Scale c n ‖critical n c‖ D :=
    ⟨i,rfl,(model_size u).trans (le_max_left _ _),o⟩
  have q := h X x m p (fun _ ↦ scale p v b₀ b₁) d z
  obtain ⟨g,r⟩ := inverse p q (one_div_pos.mpr w) j t v
  have f (z : ℂ) (m : z ∈ ball (0:ℂ) ρ) : g z ∈ frame c n ρ (1/X) :=
    ⟨by rw [r.right z m]; exact (mem_ball_zero_iff.mp m).le,r.range m⟩
  exact ⟨g,r.origin,r.analytic,r.injective,fun z m ↦ by rw [factor p,r.right _ m],
    fun z m _ l ↦ state_regular (q.scale _ (f z m).1) l,
    fun z m ↦ (q.bounds _ (f z m)).deep⟩

end Moment

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer

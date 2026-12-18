module

public import MandelbrotArea.QuadProbeCount
public import MandelbrotArea.QuadTrackPoint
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
# Uniform exponential thresholds for both logarithmic velocities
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
public theorem control (k : 1 ≤ K) (a : 0 < α) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ X : ℝ, 1 ≤ X → ∃ R : ℝ, K ≤ R ∧ 6000*R ≤ Real.exp (P*X) ∧
    ∀ {c M : ℂ} {n i : ℕ}, ‖c‖ ≤ 2 → Scale c n ‖critical n c‖ K → i < n →
      Contacts.Deep c n (Real.exp (P*X)) → Real.exp (P*X)*Weight.energy c n ≤ 1 →
      Partner c n M R (448*K) (66*π*stretch c n i) →
      ‖M‖ ≤ α/X*stretch c n i*‖rate c n‖ := by
  have v := one_pos.trans_le k
  have w : 0 < 66*π := by positivity
  obtain ⟨S,s,b⟩ := Count.annuli k w a
  obtain ⟨D,d,y⟩ := Count.costs k s
  let P := max D (2*K*(448*K)/α)
  have u : D ≤ P := le_max_left _ _
  refine ⟨P,d.trans u,?_⟩
  intro X x
  have t := one_pos.trans_le x
  obtain ⟨m,i,f⟩ := b X x
  obtain ⟨R,C,j,_,r,p,h⟩ := dominates_at k (by positivity : 0 < 448*K) w (div_pos a t) f
  have z := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right u t.le)
  have l : 6000*R ≤ Real.exp (P*X) := r.symm ▸ (y x i).1.trans z
  have q : C ≤ Real.exp (P*X) := p.symm ▸ (y x i).2.trans z
  refine ⟨R,j,l,?_⟩
  intro c M n i c₀ b₀ t₀ d₀ e₀ h₀
  obtain ⟨b,g⟩ := chain b₀
  have v₁ : 2*K*(448*K) ≤ α/X*stretch c n i := by
    rw [mul_comm (α/X),← div_le_iff₀ (div_pos a t), div_div_eq_mul_div,← div_mul_eq_mul_div]
    exact (mul_le_mul_of_nonneg_right (le_max_right D _) t.le).trans (stretch_ge d₀ b₀ t₀)
  rw [rate_eq g]
  exact h c₀ (Nat.zero_lt_of_lt t₀) g b₀ (weaker d₀ l)
    ((mul_le_mul_of_nonneg_right q (Weight.nonnegative _ _)).trans e₀) v₁ h₀

end Moment

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer

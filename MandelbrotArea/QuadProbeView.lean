module

public import MandelbrotArea.QuadProbeBalance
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
# Local expressions for a linear combination on the tested annulus
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {f g h : ℂ → ℂ} {b' : ℕ → ℂ}
public structure View (u M : ℂ) (F H : ℂ → ℂ) (a v : ℂ) (R : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ H (ball 0 R)
  formula : ∀ z ∈ zone 1 R, u^2*F (u*z) = 2*a/z^2+(v-u*M)/z+H z

@[expose] public def corrected (u M : ℂ) (H : ℂ → ℂ) := H 0 + 2*u^2*M

public lemma view (g : Chain c n b) (q : Tube c n ‖critical n c‖ A (6*R*‖critical n c‖))
    (s : Punctures.Contacts.Deep c n R) :
    View (critical n c) (mass b n) (adjusted c n ‖critical n c‖ b) (germ c n b) 1 1 R := by
  have j := regular_point g.regular le_rfl
  have p := norm_pos_iff.mpr j
  refine ⟨germ_analytic s j,?_⟩
  intro z hz
  have v := mul_lt_mul_of_pos_left hz.1 p
  have w := mul_lt_mul_of_pos_left hz.2 p
  rw [q.outside (by rw [norm_mul]; linarith only [v]) (by
    rw [norm_mul]
    linarith only [w,mul_nonneg p.le (norm_nonneg z)]), g.local_form, mul_one]

namespace View
variable (p : View u J F H a v R)
include p

public lemma subtract (q : View u M G h P L R) (x : ℂ) :
    View u (J-x*M) (fun z ↦ F z - x*G z) (fun z ↦ H z - x*h z) (a-x*P) (v-x*L) R := by
  refine ⟨fun z hz ↦ (p.analytic _ hz).sub (analyticAt_const.mul (q.analytic _ hz)),?_⟩
  intro z hz
  linear_combination p.formula z hz - x * q.formula z hz

public lemma rescaled (l : J = 0) (o : y ≠ 0) (e : w ≠ 0)
    (d : v*w = y) (i : ‖w‖ ≤ t) (r : T < ‖w‖*R) :
    EqOn (normal (a*w^2/y) (renorm y w H))
      (fun z ↦ u^2/y * F (u/w*z)) (zone t T) := by
  intro z hz
  have x := norm_pos_iff.mpr e
  have b := i.trans_lt hz.1
  have h : z/w ∈ zone 1 R := by
    constructor
    · rw [norm_div,lt_div_iff₀ x,one_mul]
      exact b
    exact mem_ball_zero_iff.mp (preimage e (mem_ball_zero_iff.mpr (hz.2.trans r)))
  have k := p.formula _ h
  rw [l,mul_zero,sub_zero,show v = y/w from (eq_div_iff e).mpr d] at k
  dsimp only
  rw [show u/w*z = u*(z/w) by ring,
    show u^2/y * F (u*(z/w)) = (u^2 * F (u*(z/w)))/y by ring,k,normal,renorm]
  have zz := norm_pos_iff.mp (x.trans b)
  field_simp

end View

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer

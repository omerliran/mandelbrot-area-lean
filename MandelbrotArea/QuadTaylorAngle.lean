module

public import MandelbrotArea.QuadTaylorLeading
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
# Opposite asymptotic directions force positive loss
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
namespace Flight
open Punctures
variable {d₀ : ℝ} {p : ℕ} {ϕ ψ : ℂ → ℝ}
namespace Jet
variable {b₁ b₂ : Fin (N+1) → ℂ} {q₁ q₂ : ℝ} {α β : ℂ}
public lemma opposed (h : (y*conj x).re ≤ 0) : ‖x‖ ≤ deficit x y := by
  have w := Complex.normSq_sub y x
  simp only [Complex.normSq_eq_norm_sq] at w
  unfold deficit
  have e : ‖y‖ ≤ ‖y-x‖ := by
    nlinarith only [sq_nonneg ‖x‖,h,w,norm_nonneg (y-x),norm_nonneg y]
  linarith only [e]

public lemma rescaled (r₀ : 1 ≤ r) (t : 0 < T)
    (l : ((y/(T:ℂ))*conj (x/(r:ℂ))).re < 0) :
    ‖x/(r:ℂ)‖ ≤ deficit x y := by
  have p := one_pos.trans_le r₀
  have e : y*conj x = ((T*r:ℝ):ℂ)*((y/(T:ℂ))*conj (x/(r:ℂ))) := by
    rw [Complex.ofReal_mul,map_div₀,Complex.conj_ofReal]
    have ht := Complex.ofReal_ne_zero.mpr t.ne'
    have hr := Complex.ofReal_ne_zero.mpr p.ne'
    field_simp
  apply le_trans _ (opposed (x:=x) (y:=y) ?_)
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le]
    exact div_le_self (norm_nonneg _) r₀
  rw [e,Complex.re_ofReal_mul]
  exact (mul_neg_of_pos_of_neg (by positivity) l).le

public theorem opposed_limit {x y : ℕ → ℂ} {r t : ℕ → ℝ} (v : α ≠ 0)
    (f : Tendsto (fun m ↦ x m/(r m:ℂ)) atTop (𝓝 α))
    (g : Tendsto (fun m ↦ y m/(t m:ℂ)) atTop (𝓝 (-4*α)))
    (a : ∀ᶠ m in atTop, 1 ≤ r m) (b : ∀ᶠ m in atTop, 0 < t m) :
    ∀ᶠ m in atTop, ‖α‖/2 < deficit (x m) (y m) := by
  have w : Tendsto (fun m ↦ ((y m/(t m:ℂ))*conj (x m/(r m:ℂ))).re)
      atTop (𝓝 ((-4*α)*conj α).re) :=
    (Complex.continuous_re.tendsto _).comp
      (g.mul ((continuous_star.tendsto _).comp f))
  have l : ((-4*α)*conj α).re < 0 := by
    rw [mul_assoc,Complex.mul_conj,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    norm_num [v]
  have k : ‖α‖/2 < ‖α‖ := by linarith only [norm_pos_iff.mpr v]
  filter_upwards [w.eventually (gt_mem_nhds l),f.norm.eventually (lt_mem_nhds k),a,b]
    with m q u h i
  exact lt_of_lt_of_le u (rescaled h i q)

end Jet

end Flight

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer

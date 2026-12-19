module

public import MandelbrotArea.QuadTaylorPacket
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
# Convergence at a moving argument outside the inner circle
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
namespace Packet
variable {P : ℕ → Packet K X B N} {s θ : ℂ} {zs ys ws : ℕ → ℂ}
public lemma squeeze {t : ℕ → ℝ} (g : Tendsto ys atTop (𝓝 y))
    (w : Tendsto t atTop (𝓝 0)) (e : ∀ᶠ i in atTop, ‖zs i - ys i‖ ≤ t i) :
    Tendsto zs atTop (𝓝 y) := by
  have l : Tendsto (fun i ↦ zs i - ys i) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) e w)
  simpa only [zero_add,sub_add_cancel] using l.add g

namespace Limit
variable (limP : Limit P s a v b₁)
include limP

public lemma subseq {φ : ℕ → ℕ} (h : Tendsto φ atTop atTop) :
    Limit (P ∘ φ) s a v b₁ :=
  ⟨limP.height.comp h,limP.quad.comp h,limP.first.comp h,limP.second.comp h,limP.coeff.comp h⟩

public theorem evaluate (h : Tendsto zs atTop (𝓝 z)) (j : 1 < ‖z‖) :
    Tendsto (fun m ↦ (P m).Q (zs m)) atTop (𝓝 (series a v b₁ z)) := by
  have u := norm_pos_iff.mp (zero_lt_one.trans j)
  have d : Tendsto (fun m ↦ poly (P m).b (zs m)) atTop (𝓝 (poly b₁ z)) :=
    tendsto_finsetSum _ (fun i _ ↦ (limP.coeff.apply_nhds i).mul (h.pow (i:ℕ)))
  have t : Tendsto (fun m ↦ series (P m).a (P m).v (P m).b (zs m)) atTop
      (𝓝 (series a v b₁ z)) :=
    (((limP.first.const_mul 2).div (h.pow 2) (pow_ne_zero 2 u)).add (limP.second.div h u)).add d
  have w := (tendsto_const_nhds.div_atTop (a:=B) limP.height).mul (h.norm.pow (N+1))
  rw [zero_mul] at w
  apply squeeze t w
  filter_upwards [h.norm.eventually (lt_mem_nhds j),
    h.norm.eventually (gt_mem_nhds (show ‖z‖ < ‖z‖+1 by linarith)),
    limP.height.eventually_gt_atTop (‖z‖+1)] with i x y t
  exact (P i).error _ ⟨x,lt_trans y t⟩

end Limit

end Packet

end Jet

end Flight

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer

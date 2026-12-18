module

public import MandelbrotArea.QuadLiftAgree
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
# Extending an inverse disk by a uniform amount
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
public structure Disk (F : ℂ → ℂ) (c : ℂ) (r : ℝ) (g : ℂ → ℂ) (U : Set ℂ) : Prop where
  origin : g 0 = c
  analytic : AnalyticOnNhd ℂ g (ball 0 r)
  right : ∀ z ∈ ball 0 r, F (g z) = z
  range : MapsTo g (ball 0 r) U

public lemma Disk.injective (p : Disk F c r g U) : InjOn g (ball 0 r) := by
  intro x hx y hy e
  rw [← p.right _ hx,e,p.right _ hy]

public lemma shrink (a : 0 < t) (b : 0 < T) (d : t ≤ T) (p : T ≤ t+r) (r₀ : 0 < r)
    (m : z ∈ ball (0:ℂ) T) :
    ((t/T:ℝ):ℂ)*z ∈ ball (0:ℂ) t ∧ z ∈ ball (((t/T:ℝ):ℂ)*z) r := by
  have x := mem_ball_zero_iff.mp m
  constructor
  · rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div,div_lt_iff₀ b]
    exact mul_lt_mul_of_pos_left x a
  have e : 0 ≤ 1-t/T := sub_nonneg.mpr ((div_le_one b).mpr d)
  rw [mem_ball,dist_eq_norm,← one_sub_mul,norm_mul,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg e]
  have w : (1-t/T)*T = T-t := by field_simp
  rcases d.eq_or_lt with v | v
  · rw [v,div_self b.ne',sub_self,zero_mul]
    exact r₀
  have j := mul_lt_mul_of_pos_left x (sub_pos.mpr ((div_lt_one b).mpr v))
  linarith only [p,w,j]

public theorem step (a : 0 < t) (b : 0 < T) (d : t ≤ T) (p : T ≤ t+r)
    (r₀ : 0 < r) (v : Disk F c t g S) (m : ∀ x ∈ S, ∃ k : ℂ → ℂ, Sheet F U x r k)
    (q : ContinuousOn F univ) : ∃ f : ℂ → ℂ, Disk F c T f U := by
  choose! G h using m
  let k := fun z : ℂ ↦ g (((t/T:ℝ):ℂ)*z)
  have s (z) (hz : z ∈ ball (0:ℂ) T) : k z ∈ S := v.range (shrink a b d p r₀ hz).1
  have e (z) (hz : z ∈ ball (0:ℂ) T) : z ∈ ball (F (k z)) r := by
    unfold k
    rw [v.right _ (shrink a b d p r₀ hz).1]
    exact (shrink a b d p r₀ hz).2
  refine ⟨fun w ↦ G (k w) w,?_,?_,?_,?_⟩
  · have y := (h _ (s 0 (mem_ball_self b))).left.self_of_nhds
    rw [show k 0 = c by rw [show k 0 = g (((t/T:ℝ):ℂ)*0) by rfl,mul_zero,v.origin],
      show F c = 0 by simpa only [v.origin] using v.right _ (mem_ball_self a)] at y
    simpa only [k,mul_zero,v.origin] using y
  · intro z hz
    have w : ContinuousAt k z := (v.analytic _ (shrink a b d p r₀ hz).1).continuousAt.comp
      (continuousAt_const.mul continuousAt_id)
    have l := isOpen_ball.eventually_mem hz
    exact follow r₀ G h k w (l.mono s) (l.mono e) (continuousOn_univ.mp q).continuousAt
  · exact fun z hz ↦ (h _ (s z hz)).right _ (e z hz)
  · exact fun z hz ↦ (h _ (s z hz)).range (e z hz)

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer

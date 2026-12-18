module

public import MandelbrotArea.QuadBandCriterion
public import MandelbrotArea.RescalePowerDisk
public import MandelbrotArea.PointwiseSplit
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
# Arbitrary transverse speed and proximity to a center from a deep return
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

namespace Weight
open Punctures Contacts

public theorem fast (p : 1 ≤ A) (j : 0 ≤ X) :
    ∃ L C : ℝ, 1000 ≤ L ∧ 0 < C ∧ ∀ {c : ℂ} {n : ℕ},
      c ∉ attracting → ‖c‖ ≤ 2 → 0 < n → Contacts.Deep c n L →
      ‖dyn c (n+1)‖ ≤ A → C*energy c n ≤ 1 → X < ‖deriv (model n) c‖ := by
  let K := max A 1024
  obtain ⟨L,C,u,v,y⟩ := bounded (p.trans (le_max_left A 1024)) j
  refine ⟨L,C,u,v,?_⟩
  intro c n a t l d q w
  have k := Rescaling.Span.Motion.floor a (weaker d u)
  have b : 1 ≤ K*‖model n c‖ := by
    linarith only [k,mul_le_mul_of_nonneg_right (le_max_right A 1024) (norm_nonneg (model n c))]
  exact lt_of_not_ge (fun h ↦ w.not_gt (y t l d ((model_size q).trans (le_max_left _ _)) b h))

public theorem proximity_test (p : 1 ≤ A) (j : 0 < r) :
    ∃ L C : ℝ, 1000 ≤ L ∧ 0 < C ∧ ∀ {c : ℂ} {n : ℕ},
      c ∉ attracting → ‖c‖ ≤ 2 → 0 < n → Contacts.Deep c n L →
      ‖dyn c (n+1)‖ ≤ A → C*energy c n ≤ 1 → proximity c n < r := by
  obtain ⟨U,u,q⟩ := on_inner p one_pos
  obtain ⟨B,_,h⟩ := q 1 le_rfl
  have k := one_pos.trans_le u
  have e := one_pos.trans_le p
  obtain ⟨L,C,t,v,y⟩ := fast p (by positivity : 0 ≤ (U+A)/(r/2))
  refine ⟨max L B,C,t.trans (le_max_left _ _),v,?_⟩
  intro c n a b l d w m
  by_contra! z
  have r₀ := y a b l (weaker d (le_max_left _ _)) w m
  have f : MapsTo (model n) (ball c (r/2)) (closedBall (model n c) (U+A)) := by
    intro x hx
    obtain ⟨_,_,g⟩ := h a (weaker d (le_max_right _ _)) w
      (show (1+1)*dist x c ≤ proximity c n by linarith only [mem_ball.mp hx,z])
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (model_size g) (model_size w))
  exact r₀.not_ge (Complex.norm_deriv_le_div_of_mapsTo_ball
    (fun x _ ↦ (model_analytic n x).differentiableAt.differentiableWithinAt) f (by positivity))

public theorem boundary (p : 1 ≤ A) (a : c ∉ attracting) (b : ‖c‖ ≤ 2)
    (q : ∀ L C : ℝ, 1000 ≤ L → 0 < C → ∃ n : ℕ, 0 < n ∧ Contacts.Deep c n L ∧
        ‖dyn c (n+1)‖ ≤ A ∧ C*energy c n ≤ 1) : c ∈ frontier M := by
  rw [← ReturnRatio.frontier_eq,frontier]
  refine ⟨Metric.mem_closure_iff.mpr ?_,fun h ↦ a (interior_subset h)⟩
  intro r j
  obtain ⟨L,C,l,v,y⟩ := proximity_test p j
  obtain ⟨n,t,d,u,w⟩ := q L C l v
  exact ⟨central (closest c n),centers_subset (central (closest c n)).property,y a b t d u w⟩

end Weight

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer

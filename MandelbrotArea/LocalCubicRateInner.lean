module

public import MandelbrotArea.LocalCubicRateFloor
public import MandelbrotArea.SurgeryShieldRead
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

/-!
# Univalence of every prefix near a noncentral attracting cycle
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Rate
variable {θ : ℝ} {g : ℂ → ℂ}

open Surgery Surgery.Capture
variable {p : ℂ} {U : Set ℂ} {f : ℂ → ℂ}

public lemma inner_inj (a : AnalyticOnNhd ℂ f Renorm.disk)
    (t : MapsTo f Renorm.disk Renorm.disk) (p : 0 < r) (h : r ≤ 1/2)
    (u : 16*r ≤ ‖deriv f 0‖) : InjOn f (ball 0 r) := by
  let G := fun w ↦ f w - deriv f 0 * w
  have v : ball (0:ℂ) r ⊆ Renorm.disk := ball_subset_ball (by linarith only [h])
  have b (z) (w : z ∈ ball (0:ℂ) r) : HasDerivAt G (deriv f z - deriv f 0) z := by
    have k := (a z (v w)).differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id' (𝕜:=ℂ) z).const_mul (deriv f 0))
    rw [mul_one] at k
    exact k
  have m (z) (w : z ∈ ball (0:ℂ) r) : ‖deriv G z‖ ≤ 8*r := by
    rw [(b z w).deriv]
    have y := mem_ball_zero_iff.mp w
    exact (analytic_variation (y.trans_le h) a t).trans
      (mul_le_mul_of_nonneg_left y.le (by norm_num))
  intro x hx y hy e
  have j := (convex_ball (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (fun z w ↦ (b z w).differentiableAt) m hx hy
  rw [show G y - G x = deriv f 0 * (x-y) by unfold G; rw [e]; ring,
    norm_mul,norm_sub_rev y x] at j
  by_contra o
  have k := norm_pos_iff.mpr (sub_ne_zero.mpr o)
  linarith only [le_of_mul_le_mul_right j k,u,p]

public lemma phase_inner (a : Large c p n g U) (h : 16*r ≤ ‖mulAt c p (n+1)‖)
    (b : 0 < r) (i : ℕ) (l : i ≤ n) :
    AnalyticOnNhd ℂ ((quad c)^[i] ∘ g) (ball 0 r) ∧
    InjOn ((quad c)^[i] ∘ g) (ball 0 r) ∧
    ∀ z ∈ ball 0 r, (quad c)^[i] (g z) ≠ 0 := by
  obtain ⟨f,d,t,_,j,k⟩ := a.normalize 1
  rw [pow_one] at j
  have w : r ≤ 1/2 := by linarith only [h,a.phase.multiplier_lt]
  have v : ball (0:ℂ) r ⊆ Renorm.disk := ball_subset_ball (by linarith only [w])
  have H := inner_inj d t b w (by rwa [j])
  have V : InjOn ((quad c)^[n+1] ∘ g) (ball 0 r) := by
    intro z hz y hy e
    apply H hz hy
    apply a.chart.bij.injOn (t (v hz)) (t (v hy))
    rw [k z (v hz),k y (v hy),mul_one]
    exact e
  have Y (m : ℕ) : AnalyticOnNhd ℂ ((quad c)^[m] ∘ g) (ball 0 r) :=
    fun _ o ↦ (iterate_entire c m _ (mem_univ _)).comp (a.chart.analytic _ (v o))
  refine ⟨Y _,?_,?_⟩
  · intro z hz y hy e
    apply V hz hy
    have q := congrArg ((quad c)^[n+1-i]) e
    simpa only [comp_apply,← iterate_add_apply,Nat.sub_add_cancel (l.trans (Nat.le_succ n))]
      using q
  intro z hz
  have E := V.deriv_ne_zero isOpen_ball hz (Y _ _ hz)
  rw [deriv_comp _ (state _ _ _).2.differentiableAt (a.chart.analytic _ (v hz)).differentiableAt,
    (state c (g z) _).2.deriv] at E
  exact point_nonzero (left_ne_zero_of_mul E) _ (Nat.lt_succ_of_le l)

end Rate

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic

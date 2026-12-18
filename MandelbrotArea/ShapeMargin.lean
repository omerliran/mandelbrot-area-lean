module

public import MandelbrotArea.ShapeExclude
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Robust exclusion of proper subperiods in the limiting quadratic family
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

public theorem margin (m : ∀ i, 0 < i → i < k → (quad a)^[i] z ≠ z) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ closedBall a d, ∀ y ∈ closedBall z d,
      ∀ i, 0 < i → i < k → d < ‖(quad x)^[i] y - y‖ := by
  let E (i : ℕ) (w : ℂ × ℂ × ℝ) := ‖(quad w.1)^[i] w.2.1 - w.2.1‖
  have c (i : ℕ) : Continuous (E i) := by
    have u := (continuous_orbit i).fst.comp
      (show Continuous (fun w : ℂ × ℂ × ℝ ↦ (w.1,w.2.1)) from
        continuous_fst.prodMk continuous_snd.fst)
    simp only [comp_def,(state _ _ _).1] at u
    exact (u.sub continuous_snd.fst).norm
  have q : ∀ᶠ w : ℂ × ℂ × ℝ in 𝓝 (a,z,0), ∀ i ∈ Ioo 0 k, w.2.2 < E i w := by
    rw [eventually_all_finite (finite_Ioo 0 k)]
    intro i g
    exact continuous_snd.snd.continuousAt.eventually_lt (c i).continuousAt
      (norm_pos_iff.mpr (sub_ne_zero.mpr (m _ g.1 g.2)))
  obtain ⟨d,p,b⟩ := nhds_basis_closedBall.eventually_iff.mp q
  refine ⟨d,p,fun x u y v i l h ↦ b (x:=(x,y,d)) ?_ i ⟨l,h⟩⟩
  rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq]
  exact max_le (mem_closedBall.mp u) (max_le (mem_closedBall.mp v)
    (by simp [abs_of_pos p]))

public lemma slope_ball (e : critical n a = 0) (o : 0 < δ) :
    ∃ (r T : ℝ), 0 < r ∧ r ≤ δ ∧ 0 < T ∧ ∀ z ∈ sphere a r, T ≤ ‖critical n z‖ := by
  let D := ‖deriv (critical n) a‖
  have p : 0 < D := norm_pos_iff.mpr (center_simple e)
  have c := (continuousAt_dslope_same.mpr (critical_entire n a)).norm
  have t : D/2 < ‖dslope (critical n) a a‖ := by rw [dslope_same]; exact half_lt_self p
  obtain ⟨s,h,b⟩ := nhds_basis_closedBall.eventually_iff.mp
    (continuousAt_const.eventually_lt c t)
  let r := min s δ
  have g : 0 < r := lt_min h o
  refine ⟨r,r*(D/2),g,min_le_right _ _,by positivity,?_⟩
  intro z hz
  have v := b (closedBall_subset_closedBall (min_le_left _ _) (sphere_subset_closedBall hz))
  have u := congrArg norm (sub_smul_dslope (critical n) a z)
  rw [smul_eq_mul,norm_mul,← dist_eq_norm,mem_sphere.mp hz,e,sub_zero] at u
  rw [← u]
  exact mul_le_mul_of_nonneg_left (le_of_lt v) g.le

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits

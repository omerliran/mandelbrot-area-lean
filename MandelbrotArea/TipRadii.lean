module

public import MandelbrotArea.TipBarrier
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Arbitrarily small separating circles

At minus two, take repeated positive preimages of zero approaching
two, then a preimage of the negative of the result. Both ends of
the resulting diameter reach minus two while zero reaches two.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Tip
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P K U V : Set ℂ}

open Expansion

public lemma critical_two (j : ℕ) : point (-2) 0 (j+2) = 2 := by
  induction j with
  | zero => norm_num [point,iterate_succ_apply,quad]
  | succ j ih =>
    rw [show j+1+2 = j+2+1 by omega,point_step,ih,quad]
    norm_num

public lemma backward (n : ℕ) :
    ∃ x : ℝ, 0 ≤ x ∧ x < 2 ∧ 2-x ≤ 2*(1/2:ℝ)^n ∧ point (-2) x n = 0 := by
  induction n with
  | zero => exact ⟨0,le_rfl,by norm_num,by norm_num,by simp [point]⟩
  | succ n ih =>
    obtain ⟨x,l,v,d,e⟩ := ih
    let y := Real.sqrt (2+x)
    have u : 0 ≤ y := Real.sqrt_nonneg _
    have t : y^2 = 2+x := Real.sq_sqrt (by linarith)
    refine ⟨y,u,by nlinarith,?_,?_⟩
    · rw [pow_succ]
      nlinarith [show y < 2 by nlinarith]
    · have b : quad (-2) y = (x:ℂ) := by
        rw [quad,← Complex.ofReal_pow,t]
        push_cast
        ring
      unfold point
      rw [iterate_succ_apply,b]
      exact e

public theorem radius (p : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∃ j,
      point (-2) 0 j = 2 ∧ point (-2) r j = -2 ∧ point (-2) (-(r:ℂ)) j = -2 := by
  have u := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul 2
  rw [mul_zero] at u
  obtain ⟨n,d,h⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (u.eventually_lt_const (sq_pos_of_pos p))).exists
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero d.ne'
  obtain ⟨x,_,v,l,e⟩ := backward (m+1)
  let r := Real.sqrt (2-x)
  have y : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have f : r^2 = 2-x := Real.sq_sqrt (by linarith)
  have a : point (-2) r (m+1+2) = -2 := by
    have b : quad (-2) r = -(x:ℂ) := by
      rw [quad,← Complex.ofReal_pow,f]
      push_cast
      ring
    have k : point (-2) (-(x:ℂ)) (m+1) = 0 := by
      unfold point at e ⊢
      rw [iterate_succ_apply,quad,neg_sq,← quad,← iterate_succ_apply,e]
    rw [show m+1+2=m+1+1+1 by omega,point_step]
    have t : point (-2) r (m+1+1) = 0 := by
      unfold point
      rw [iterate_succ_apply,b]
      exact k
    rw [t,quad]
    norm_num
  refine ⟨r,y,?_,_,critical_two (m+1),a,?_⟩
  · have t : 2*(1/2:ℝ)^(m+1) < R^2 := h
    exact lt_of_pow_lt_pow_left₀ 2 p.le ((f.trans_le l).trans_lt t)
  · unfold point
    rw [iterate_succ_apply,quad,neg_sq,← quad,← iterate_succ_apply]
    exact a

public lemma rim (p : 0 < r) (a : point (-2) r i = -2) (b : point (-2) (-(r:ℂ)) i = -2) :
    ∀ᶠ c in 𝓝 (-2:ℂ), ∀ z, bounded c z → ‖z‖ = r → point c z i ∈ side c false := by
  let W : Set (ℂ × ℂ) := {w | ‖w.2‖ ≠ r} ∪ {w | (point w.1 w.2 i).re+1 < -1/16}
  have op : IsOpen W := (isOpen_ne_fun continuous_snd.norm continuous_const).union
    (isOpen_lt ((Complex.continuous_re.comp (point_continuous i)).add continuous_const)
      continuous_const)
  have e (z) (h : bounded (-2) z) : ((-2:ℂ),z) ∈ W := by
    by_cases t : ‖z‖ = r
    · have w : (z.re:ℂ) = z := Complex.ext rfl (by rw [Complex.ofReal_im,real h])
      have j : |z.re| = r := by rw [← Real.norm_eq_abs,← Complex.norm_real,w,t]
      have q : point (-2) z i = -2 := by
        rw [← w]
        rcases (abs_eq p.le).mp j with v|v
        · rwa [v]
        · rwa [v,Complex.ofReal_neg]
      exact Or.inr (show (point (-2) z i).re + 1 < -1/16 by rw [q]; norm_num)
    · exact Or.inl t
  filter_upwards [nearby op e] with c k z hz v using outside ((k z hz).resolve_left (fun t ↦ t v))

public theorem shrink (p : 0 < R) :
    ∃ N, ∀ᶠ c in 𝓝 (-2:ℂ), ∀ q ≥ N, ∀ U V, Level c q U V →
      ∀ z ∈ filled ((quad c)^[q]) U, ‖z‖ < R := by
  obtain ⟨r,a,v,j,t,k,l⟩ := radius (lt_min p (by norm_num : (0:ℝ) < 1/2))
  have d : Continuous (fun c ↦ (point c 0 j).re + 1) :=
    (Complex.continuous_re.comp ((point_continuous j).comp
      (continuous_id.prodMk continuous_const))).add continuous_const
  have h := (d.tendsto (-2)).eventually_const_lt
    (show 1/16 < (point (-2) 0 j).re + 1 by rw [t]; norm_num)
  refine ⟨j,?_⟩
  filter_upwards [narrow,rim a k l,h] with c m e g q b U V u z hz
  exact (barrier u m b a (v.le.trans (min_le_right _ _)) (outside g) e z hz).trans
    (v.trans_le (min_le_left _ _))

end
end MandelbrotArea.Periods.Renorm.Tip

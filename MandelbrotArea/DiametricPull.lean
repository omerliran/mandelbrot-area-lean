module

public import MandelbrotArea.DiametricStep
public import MandelbrotArea.RealJets
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Controlling the reciprocal difference on a full pullback
-/
open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section

namespace Diametric

open Real Doubling RealBounds Expansion
variable {x y t b a c d u v s r R L U A B : ℝ} {z w D : ℂ} {n q i j m : ℕ} {f g : ℂ → ℂ}

public lemma lift (k : c ≤ A) (p : realMap c x ∈ Ioo A B) :
    ∃ L U, Lifts c L U A B ∧ x ∈ Ioo L U := by
  let l := Real.sqrt (A-c)
  let u := Real.sqrt (B-c)
  have a : 0 ≤ l := Real.sqrt_nonneg _
  have b : 0 ≤ u := Real.sqrt_nonneg _
  have d : A = realMap c l := by
    rw [realMap,show l^2 = A-c from Real.sq_sqrt (by linarith),sub_add_cancel]
  have e : B = realMap c u := by
    rw [realMap,show u^2 = B-c from Real.sq_sqrt (by linarith [p.1,p.2]),sub_add_cancel]
  rw [d,e,mem_Ioo] at p
  simp only [realMap] at p
  rcases le_total 0 x with y|y
  · exact ⟨l,u,Or.inl ⟨a,d,e⟩,by nlinarith [p.1],by nlinarith [p.2]⟩
  exact ⟨-u,-l,Or.inr ⟨neg_nonpos.mpr a,by simpa only [realMap,neg_sq] using d,
    by simpa only [realMap,neg_sq] using e⟩,by nlinarith [p.2],by nlinarith [p.1]⟩

public lemma real_iterate (x c : ℝ) (n : ℕ) :
    (↑((realMap c)^[n] x):ℂ) = (quad (c:ℂ))^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',realMap,quad,Complex.ofReal_add,
      Complex.ofReal_pow,ih]

public lemma zero_inside (p : y ∈ Ioo A B) :
    (0:ℂ) ∈ round (A-y)⁻¹ (B-y)⁻¹ := by
  rw [← Complex.ofReal_zero,round_real]
  exact ⟨inv_lt_zero.mpr (sub_neg.mpr p.1),inv_pos.mpr (sub_pos.mpr p.2)⟩

/-- The two real endpoints of the target keep the normalized
difference of the reciprocal increments in a round disk. -/
public theorem pull (p : y ∈ Ioo A B) (e : (realMap c)^[n] x = y)
    (l : ∀ j < n, Q c (j+1) ∉ Ioo A B) :
    ∃ g : ℂ → ℂ, g y = x ∧ ∀ z ∈ round A B,
      AnalyticAt ℂ g z ∧ (quad (c:ℂ))^[n] (g z) = z ∧
      (z-y)⁻¹-(mulAt c x n*(g z-x))⁻¹ ∈ round (A-y)⁻¹ (B-y)⁻¹ := by
  subst y
  induction n generalizing A B with
  | zero =>
    refine ⟨id,rfl,fun _ _ ↦ ⟨analyticAt_id,rfl,?_⟩⟩
    rw [show mulAt c x 0 = 1 from rfl,one_mul,id_eq,iterate_zero_apply,sub_self]
    exact zero_inside p
  | succ n ih =>
    let u := (realMap c)^[n] x
    rw [iterate_succ_apply'] at p ⊢
    have k : c ≤ A := by
      by_contra! h
      apply l 0 (Nat.succ_pos _)
      rw [Q_next,Q_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
      exact ⟨h,lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) p.2⟩
    obtain ⟨L,U,j,v⟩ := lift k p
    have m (i : ℕ) (w : i < n) : Q c (i+1) ∉ Ioo L U := by
      intro b
      apply l (i+1) (Nat.succ_lt_succ w)
      rw [Q_next]
      exact j.maps b
    obtain ⟨g,d,G⟩ := ih m v
    obtain ⟨f,t,F⟩ := j.inverse v.1 v.2
    refine ⟨g ∘ f,by rw [comp_apply,t,d],fun z hz ↦ ?_⟩
    obtain ⟨r,o,b⟩ := F z hz
    obtain ⟨a,q,h⟩ := G _ r
    refine ⟨a.comp b,by rw [comp_apply,iterate_succ_apply',q,o],?_⟩
    by_cases y : z = ↑(realMap c u)
    · subst z
      unfold u
      rw [comp_apply,t,d,sub_self,sub_self,mul_zero,inv_zero,sub_self]
      exact zero_inside p
    have k := step j v.1 v.2 r (by rw [o]; exact y) h
    rw [o] at k
    rw [comp_apply,mulAt_step,point,← real_iterate,mul_assoc (2* _)]
    exact k

end Diametric

end
end MandelbrotArea.Periods.Renorm.Visits

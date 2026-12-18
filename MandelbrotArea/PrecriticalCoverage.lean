module

public import MandelbrotArea.IsolatedCenters
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
Coverage tests in terms of gaps between center parameters
and the orbit in one dynamical plane. The isolated version needs no
additional precritical point. The general version tolerates any
number of nearby centers of the same period.
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Schottky
noncomputable section

variable {a c : ℂ} {K r : ℝ} {n : ℕ}

@[expose] public def Test (c : ℂ) (n : ℕ) (K : ℝ) : Prop :=
  ∃ a r k m, k+m = n ∧ 0 < r ∧ critical n a = 0 ∧ clear a r n ∧
    ((∃ i < m, ∃ j < m, ∃ x z, (quad a)^[i] x = 0 ∧ (quad a)^[j] z = 0 ∧ z ≠ x ∧
      dist c a * ‖dyn a n‖^2 * cost (critical k a) x z ≤ K*r*‖dyn a k‖) ∨
    (0 < m ∧ isolated a r n ∧
      dist c a * ‖dyn a n‖^2 * ‖critical k a‖ ≤ K*r*‖dyn a k‖))

public lemma root_index (h : critical n a = 0) (b : ∀ i < n, critical i a ≠ 0) :
    ∃ U : ↑components, Periods.period U = n+1 ∧ (central U).val = a ∧
      jac U = ‖centerDerivative a n‖ := by
  let s : ↑centers := ⟨a,n,h⟩
  let U := componentOf s
  have d : central U = s := center_bijection.injective (central_spec U)
  have t : index s = n := by
    rcases lt_trichotomy (index s) n with g|g|g
    · exact (b _ g (index_spec s).1).elim
    · exact g
    · exact ((index_spec s).2 _ g h).elim
  have e : Periods.period U = n+1 := by
    have f : Periods.period U - 1 = n := t
    have := period_pos U
    omega
  exact ⟨U,e,congrArg Subtype.val d,by rw [jac,e,d,Nat.add_sub_cancel]⟩

public theorem Test.bound (p : Test c n K) (u : 0 < K) :
    ∃ U : ↑components, Periods.period U = n+1 ∧ score c U ≤ (25344*K)^2 := by
  obtain ⟨a,r,k,m,rfl,y,e,h,t⟩ := p
  obtain ⟨U,s,b,j⟩ := root_index e (h _ (mem_ball_self y))
  refine ⟨U,s,?_⟩
  rw [score,b,j]
  have l : 0 < ‖dyn a k‖ := norm_pos_iff.mpr
    (dyn_before_return (fun i v ↦ h _ (mem_ball_self y) i (by omega)))
  apply pow_le_pow_left₀ (by positivity)
  apply le_of_mul_le_mul_right _ (mul_pos y l)
  rcases t with ⟨i,w,j,d,x,z,f,g,q,B⟩|⟨w,d,B⟩
  · have v := phase h y e w d f g q
    linarith [mul_le_mul_of_nonneg_left v (dist_nonneg (x := c) (y := a)),
      mul_pos u (mul_pos y l)]
  · have v := antipode d y e w
    linarith [mul_le_mul_of_nonneg_left v (dist_nonneg (x := c) (y := a))]

public theorem coverage (u : 0 < K) (h : ∃ᶠ n : ℕ in atTop, Test c n K) : Ample c := by
  obtain ⟨p,m,t⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp h)
  choose U per b using fun j ↦ (t j).bound u
  have i : Injective U := fun _ _ e ↦
    m.injective (Nat.succ.inj ((per _).symm.trans ((congrArg Periods.period e).trans (per _))))
  exact ample_of_scores U i (show 0 < (25344*K)^2 by positivity) fun j ↦
    (b j).trans (le_mul_of_one_le_right (by positivity) (by simp))

public theorem obstruction (h : ¬Ample c) (u : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ¬Test c n K :=
  not_frequently.mp (fun z ↦ h (coverage u z))

end
end MandelbrotArea.Schottky

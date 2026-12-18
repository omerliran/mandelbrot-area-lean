module

public import MandelbrotArea.NearNeutral
public import MandelbrotArea.QuotientCycle
public import MandelbrotArea.PointwiseSplit
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.BorelCaratheodory
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Every neutral cycle is a boundary parameter

After a small change in multiplier the cycle attracts. A second
attractor would force agreement of both multipliers at a common
iterate, contradicting persistence of a strictly smaller modulus.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.NeutralCycle
noncomputable section

variable {c p z b : ℂ} {m n q : ℕ} {r : ℝ}

private lemma repeat_attracts (v : 0 < q) (u : 0 < m) (h : (orbit c p q).1 = p)
    (l : ‖(orbit c p q).2‖ < 1) : Attracts c p (q*m) := by
  have f : (quad c)^[q] p = p := (state _ _ _).1.symm.trans h
  refine ⟨Nat.mul_pos v u,by rw [iterate_mul,iterate_fixed f],_,
    (state c p _).2,?_⟩
  change ‖mulAt c p (q*m)‖ < 1
  rw [weight_pow f,norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) l u.ne'

public lemma attracting_powers (v : 0 < q) (u : 0 < m) (h : (orbit c p q).1 = p)
    (l : ‖(orbit c p q).2‖ < 1) (e : (orbit c z m).1 = z) (s : ‖(orbit c z m).2‖ < 1) :
    (orbit c p q).2 ^ m = (orbit c z m).2 ^ q := by
  have w := repeat_attracts v u h l
  have d := repeat_attracts u v e s
  rw [Nat.mul_comm m] at d
  have t : mulAt c p (q*m) = mulAt c z (q*m) := by
    obtain ⟨j,jp⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos v u).ne'
    rw [jp] at w d ⊢
    exact same_multiplier w d
  rw [weight_pow ((state _ _ _).1.symm.trans h),Nat.mul_comm,
    weight_pow ((state _ _ _).1.symm.trans e)] at t
  exact t

public theorem boundary (a : c ∈ neutral) : c ∈ frontier M := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp a
  rw [← ReturnRatio.frontier_eq,frontier,attracting_open.interior_eq]
  constructor
  · refine mem_closure_iff_nhds.mpr fun S hS ↦ ?_
    obtain ⟨z,hz,p,e,w,_⟩ := nearby (Nat.succ_pos n) hn hS 0 zero_lt_one 1
    exact ⟨z,hz,mem_iUnion.mpr ⟨n+1,p,e,w⟩⟩
  · intro h
    obtain ⟨m,hm⟩ := mem_iUnion.mp h
    have u : 0 < m := (mem_test.mp hm).choose_spec.pos
    obtain ⟨p,hp,l⟩ := hm
    obtain ⟨r,s,k⟩ := exists_between l
    have j : c ∈ window m r := ⟨p,hp,s⟩
    obtain ⟨z,⟨x,f,g⟩,y,e,w,t⟩ := nearby (Nat.succ_pos n) hn
      ((isOpen_window m k.le).mem_nhds j) r k m
    have b := congrArg norm (attracting_powers (Nat.succ_pos n) u e w f (g.trans k))
    rw [norm_pow,norm_pow] at b
    rw [b,pow_succ] at t
    exact t.not_ge ((mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (g.trans k).le)).trans g.le)

public theorem neutral_subset : neutral ⊆ frontier M := fun _ ↦ boundary

end
end MandelbrotArea.Periods.NeutralCycle

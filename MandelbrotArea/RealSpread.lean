module

public import MandelbrotArea.RealNeutral
public import MandelbrotArea.AttractDecay
public import MandelbrotArea.RealCoverage
public import MandelbrotArea.RealLevels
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
import Ray.Multibrot.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Expansion versus displacement along the real critical orbit

On the compact set of real non-attracting parameters whose first
two returns have opposite signs, a small displacement under the
return map forces a definite amount of expansion. The constants
depend only on the period.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Kneading
noncomputable section


open RealBounds
variable {a c x y z : ℝ} {q i j n k m : ℕ}

public lemma Q_small (h : (x:ℂ) ∈ M) (i : ℕ) : |Q x i| ≤ 2 := by
  cases i with
  | zero => simp [Q_zero]
  | succ i =>
    have a := critical_bound h i
    rwa [crit_Q,Complex.norm_real,Real.norm_eq_abs] at a

public lemma Q_alive (h : (x:ℂ) ∈ exceptional) (p : 0 < i) : Q x i ≠ 0 :=
  fun e ↦ h.2 (mem_iUnion.mpr ⟨i,mem_test.mpr ⟨_,zero_cycle p e⟩⟩)

public lemma real_compact : IsCompact {x : ℝ | (x:ℂ) ∈ exceptional} := by
  have cl : IsClosed M := by rw [M_eq_multibrot]; exact isCompact_multibrot.isClosed
  have v : IsClosed exceptional := cl.sdiff attracting_open
  apply (isCompact_closedBall (0:ℝ) 2).of_isClosed_subset (v.preimage Complex.continuous_ofReal)
  intro x hx
  have a : ‖(x:ℂ)‖ ≤ 2 := critical_bound hx.1 0
  exact mem_closedBall_zero_iff.mpr (by rwa [Complex.norm_real] at a)

@[expose] public def frame (q : ℕ) :=
  ({x : ℝ | (x:ℂ) ∈ exceptional} ∩ {x : ℝ | Q x (q*2)*Q x q ≤ 0}) ×ˢ
    closedBall (0:ℝ) 2

public lemma compact_frame (q : ℕ) : IsCompact (frame q) :=
  (real_compact.inter_right (isClosed_le ((continuous_Q _).mul (continuous_Q _))
    continuous_const)).prod (isCompact_closedBall _ _)

public lemma member (r : Row x q) (i : ℕ) : (x,Q x i) ∈ frame q := by
  have h := r.infinite.infinite.exceptional_mem
  exact ⟨⟨h,by change Q x (q*2)*Q x q ≤ 0; rw [Nat.mul_two]; exact r.flips.le⟩,
    mem_closedBall_zero_iff.mpr (Q_small h.1 i)⟩

@[expose] public def cost (q : ℕ) (a : ℝ × ℝ) :=
  ‖(orbit a.1 a.2 q).1 - (a.2:ℂ)‖ + max (‖mulAt a.1 a.2 q‖-1) 0

public lemma continuous_cost (q : ℕ) : Continuous (cost q) := by
  have z : Continuous (fun a : ℝ × ℝ ↦ orbit a.1 a.2 q) :=
    (continuous_orbit q).comp ((Complex.continuous_ofReal.comp continuous_fst).prodMk
      (Complex.continuous_ofReal.comp continuous_snd))
  exact (z.fst.sub (Complex.continuous_ofReal.comp continuous_snd)).norm.add
    ((z.snd.norm.sub continuous_const).max continuous_const)

public lemma positive_cost (p : 0 < q) (a : ℝ × ℝ) (h : a ∈ frame q) : 0 < cost q a := by
  obtain ⟨x,y⟩ := a
  obtain ⟨⟨e,s⟩,_⟩ := h
  change (x:ℂ) ∈ exceptional at e
  have k : Q x (q*2)*Q x q < 0 :=
    lt_of_le_of_ne s (mul_ne_zero (Q_alive e (by omega)) (Q_alive e p))
  unfold cost
  dsimp only
  rw [(state _ _ _).1]
  by_cases u : (quad (x:ℂ))^[q] (y:ℂ) = y
  · exact add_pos_of_nonneg_of_pos (norm_nonneg _) ((sub_pos.mpr (repelling e.1 p k u)).trans_le
      (le_max_left _ _))
  · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr u)) (le_max_right _ _)

public theorem uniform_cost (p : 0 < q) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, Row x q → ∀ i : ℕ,
      a ≤ |Q x (q+i) - Q x i| + max (‖mulAt x (Q x i) q‖-1) 0 := by
  rcases (frame q).eq_empty_or_nonempty with e | v
  · exact ⟨1,one_pos,fun x r i ↦ (notMem_empty _ (e ▸ member r i)).elim⟩
  obtain ⟨w,hw,m⟩ := (compact_frame q).exists_isMinOn v (continuous_cost q).continuousOn
  refine ⟨cost q w,positive_cost p w hw,fun x r i ↦ ?_⟩
  have h : cost q w ≤ cost q (x,Q x i) := m (member r i)
  conv_rhs at h =>
    unfold cost
    dsimp only
    rw [(state _ _ _).1,coe_Q,← iterate_add_apply,← coe_Q,← coe_Q,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact h

end
end MandelbrotArea.Periods.Renorm.Kneading

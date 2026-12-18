module

public import MandelbrotArea.SignedCoverage
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Order of the precritical marks along the whole real segment
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

variable {j : ℕ}

/-- Coincidence at distinct times would force an earlier landing. -/
public lemma no_coincidence (h : Shadow t q z) (u : i < j) (b : j < q) :
    mark q i t ≠ mark q j t := by
  induction i generalizing j with
  | zero =>
    obtain _|j := j
    · omega
    exact (mark_ne h (i:=j) (by omega)).symm
  | succ i ih =>
    obtain _|j := j
    · omega
    intro e
    apply ih (j:=j) (by omega) (by omega)
    rw [mark_step h (i:=i) (by omega),mark_step h (i:=j) (by omega),e]

public lemma continuous_mark (w : Row c q) (u : i < q) :
    ContinuousOn (mark q i) (Icc c w.record.root) :=
  fun _ l ↦ (analytic_mark (along w l).exists.choose_spec u).continuousAt.continuousWithinAt

public lemma preserve_order (w : Row c q) (u : i < q) (b : j < q)
    (p : mark q i w.record.root < mark q j w.record.root)
    (l : t ∈ Icc c w.record.root) :
    mark q i t < mark q j t := by
  by_contra! e
  have d := (continuous_mark w b).sub (continuous_mark w u)
  obtain ⟨y,m,h⟩ := intermediate_value_Icc l.2
    (d.mono (Icc_subset_Icc l.1 le_rfl)) (show (0:ℝ) ∈ Icc _ _ from
      ⟨sub_nonpos.mpr e,sub_nonneg.mpr p.le⟩)
  have a := (along w (Icc_subset_Icc l.1 le_rfl m)).exists.choose_spec
  have k : mark q j y = mark q i y := sub_eq_zero.mp h
  rcases lt_trichotomy i j with r|r|r
  · exact no_coincidence a r b k.symm
  · subst i; exact p.false
  · exact no_coincidence a r u k

public theorem least_mark (w : Row c q) (b : i < q-1)
    (l : t ∈ Icc c w.record.root) :
    mark q (q-1) t < mark q i t := by
  have p := w.pos
  have y := at_center w.record.hit
  refine preserve_order w (by omega) (by omega) ?_ l
  rw [start y p,Complex.ofReal_re,mark_step y b]
  exact lt_add_of_pos_left _ (sq_pos_of_ne_zero (mark_ne y b))

public theorem above_parameter (w : Row c q) (b : t ∈ Ico c w.record.root) :
    t < mark q (q-1) t := by
  have p := w.pos
  obtain ⟨x,h⟩ := (along w (left_mem_Icc.mpr w.record.leg.lt.le)).exists
  have r : c < mark q (q-1) c := by rw [start h p]; exact h.right w
  by_contra! e
  have d := (continuous_mark w (i:=q-1) (by omega)).sub continuousOn_id
  obtain ⟨y,m,v⟩ := intermediate_value_Icc' b.1
    (d.mono (Icc_subset_Icc le_rfl b.2.le)) (show (0:ℝ) ∈ Icc _ _ from
      ⟨sub_nonpos.mpr e,sub_nonneg.mpr r.le⟩)
  obtain ⟨s,u⟩ := (along w (Icc_subset_Icc le_rfl b.2.le m)).exists
  have g : mark q (q-1) y = y := sub_eq_zero.mp v
  rw [start u p] at g
  have j : (y:ℂ) = s := g ▸ u.coe one_pos p
  have n := u.ends
  rw [← j,← critical_eq,crit_Q,Nat.sub_add_cancel p] at n
  apply w.record.leg.free y ⟨m.1,m.2.trans_lt b.2⟩ q p le_rfl
  exact_mod_cast n

end
end MandelbrotArea.Rigidity.Segment

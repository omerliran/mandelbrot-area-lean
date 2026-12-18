module

public import MandelbrotArea.RimReturnStripBounds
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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# A uniform phase bound on the entire real return interval
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

public lemma track_bounds (r : Track t q) (s : Shadow t q z) (b : 0 ∈ tile t q q)
    (a : j = 0 ∨ j = q) :
    |Q t (q+j)| ≤ 2*(realWeight t z q * |z.re-Q t (1+j)|) ∧
      realWeight t z q * |z.re-Q t (1+j)| ≤ 8*|Q t (q+j)| := by
  have y : |Q t (q+j)| ≤ |Q t q| := by
    rcases a with rfl|rfl
    · exact le_rfl
    exact r.closer.le
  refine compare (abs_pos.mpr r.nonzero) y (by unfold realWeight;positivity) ?_
  intro x hx
  have e := s.control r r.pos le_rfl (r.symmetric (by norm_num : (1:ℝ) < 23/20)
    (fun _ ↦ r.padded b)) hx a
  rwa [realMark,s.ends,Complex.zero_re] at e

public theorem closeness (w : Row c q) (b : t ∈ Ico c w.record.root) (s : Shadow t q z) :
    |Q t q| ≤ 2*(realWeight t z q * |z.re-t|) ∧
      realWeight t z q * |z.re-t| ≤ 8*|Q t q| := by
  rcases le_total (|Q t q|^2) (z.re-t) with u|u
  · exact (Strip.of_row w b s u).closeness
  have p := above_parameter w b
  rw [start s w.pos] at p
  have r := w.along b
  have h := track_bounds r s (crossing r s p.le u) (j:=0) (Or.inl rfl)
  rwa [Nat.add_zero,Nat.add_zero,show Q t 1=t by simp [Q,quad]] at h

public theorem scale (w : Row c q) (b : t ∈ Ico c w.record.root) (s : Shadow t q z) :
    realWeight t z q * |Q t q| ≤ 16 := by
  have d := (closeness w b s).2
  have r := w.along b
  have a := abs_pos.mpr r.nonzero
  have e : t < z.re := by rw [← start s w.pos];exact above_parameter w b
  have m : 0 ≤ realWeight t z q := norm_nonneg _
  rcases le_total (|Q t q|^2) (z.re-t) with u|u
  · rw [abs_of_pos (sub_pos.mpr e)] at d
    apply le_of_mul_le_mul_right _ a
    linarith only [d,a,mul_le_mul_of_nonneg_left u m]
  have h := (track_bounds r s (crossing r s e.le u) (j:=q) (Or.inr rfl)).2
  have g := abs_sub_le t z.re (Q t (1+q))
  rw [abs_sub_comm t z.re] at g
  have y : |t-Q t (1+q)| = |Q t q|^2 := by
    rw [← start_width,width_eq,show Q t 1=t by simp [Q,quad]]
  rw [y] at g
  apply le_of_mul_le_mul_right _ a
  linarith only [h,d,r.closer,mul_le_mul_of_nonneg_left g m]

public theorem bound (w : Row c q) (b : t ∈ Icc c w.record.root) :
    0 ≤ P q (q-1) t ∧ P q (q-1) t ≤ 128 := by
  rcases b.2.eq_or_lt with v|v
  · rw [v,(terminal w.record.hit).1]
    norm_num
  have e : t ∈ Ico c w.record.root := ⟨b.1,v⟩
  obtain ⟨z,s⟩ := (along w b).exists
  have u := (closeness w e s).2
  have a := scale w e s
  have p := sub_pos.mpr (above_parameter w e)
  rw [start s w.pos] at p
  rw [abs_of_pos p] at u
  rw [P,start s w.pos,← sq_abs (D q (q-1) t),D_abs s w.pos]
  refine ⟨mul_nonneg (sq_nonneg _) p.le,?_⟩
  have m : 0 ≤ realWeight t z q := norm_nonneg _
  linarith only [a,mul_le_mul_of_nonneg_left u m]

end Inverse

end
end MandelbrotArea.Rigidity.Segment

module

public import MandelbrotArea.LocalCubicTargetArithmetic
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
# A disk centered at an earlier visit with nearly minimal derivative
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Target
variable {w : ℕ → ℝ}

public structure Region (c : ℂ) (n i N : ℕ) (R A : ℝ) : Prop where
  time : i ≤ n
  bound : ‖dyn c i‖ ≤ ‖dyn c n‖
  width : A = (N:ℝ)^4*‖critical n c‖^2*‖dyn c i‖
  pos : 0 < A
  room : 2*dist (critical i c) (critical n c) + 4*A ≤ R
  domain : R ≤ ‖critical n c‖
  earlier : ∀ j ≤ i, dist (critical j c) (critical i c) ≤ A → ‖dyn c i‖/2 ≤ ‖dyn c j‖

public lemma region (s : NoShort c (n+1)) (p : 0 < R) (u : R ≤ ‖critical n c‖)
    (l : 0 < N) (a : 2*(N:ℝ)^4*‖critical n c‖*‖dyn c (n+1)‖ ≤ R) :
    ∃ i A, Region c n i N R A := by
  let D := (N:ℝ)^4*‖critical n c‖^2
  have w := p.trans_le u
  have d : 0 < D := by unfold D; positivity
  obtain ⟨i,j,e,v,z⟩ := select c n d.le
  have f := norm_pos_iff.mpr (s.weaken (show i ≤ n+1 by omega)).nonzero
  refine ⟨i,D*‖dyn c i‖,j,e,rfl,mul_pos d f,?_,u,z⟩
  rw [Rescaling.critical_step] at a
  unfold D at v ⊢
  linarith only [v,a]

namespace Region
variable (h : Region c n i N R A)
include h

public lemma geometry : A ≤ ‖critical i c‖ ∧ ‖critical n c‖ ≤ 2*‖critical i c‖ ∧
    ‖critical i c‖ ≤ 2*‖critical n c‖ := by
  have j := dist_triangle (critical n c) (critical i c) 0
  have k := dist_triangle (critical i c) (critical n c) 0
  rw [dist_zero_right,dist_zero_right,dist_comm (critical n c)] at j
  rw [dist_zero_right,dist_zero_right] at k
  exact ⟨by linarith only [h.room,h.domain,h.pos,j,norm_nonneg (critical n c)],
    by linarith only [h.room,h.domain,h.pos,j],by linarith only [h.room,h.domain,h.pos,k,norm_nonneg (critical n c)]⟩

public lemma start (t : Start c (critical n c) m R) : Start c (critical i c) m A := by
  intro k v
  linarith only [h.room,h.pos,t k v,dist_triangle (critical k c) (critical i c) (critical n c),
    dist_nonneg (x:=critical i c) (y:=critical n c)]

public lemma range (a : j ∈ hits c (critical i c) i A) :
    ‖dyn c i‖/2 ≤ ‖dyn c j‖ ∧ ‖dyn c j‖ ≤ (N:ℝ)^4*(‖dyn c i‖/2) := by
  obtain ⟨e,v,u⟩ := Finset.mem_filter.mp a
  refine ⟨h.earlier j (Nat.le_of_lt_succ (Finset.mem_range.mp e)) v,?_⟩
  have q := h.pos.trans_le h.geometry.1
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos q)
  have w := pow_le_pow_left₀ (norm_nonneg _) h.geometry.2.1 2
  rw [h.width] at u
  linarith only [u,mul_le_mul_of_nonneg_right w
    (show 0 ≤ (N:ℝ)^4*‖dyn c i‖ by positivity),
    mul_nonneg (sq_nonneg ‖critical i c‖) (norm_nonneg (dyn c j))]

end Region

end Target

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic

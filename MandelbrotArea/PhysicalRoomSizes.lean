module

public import MandelbrotArea.PhysicalRoomBounds
public import MandelbrotArea.PhysicalRoomCollar
public import MandelbrotArea.PhysicalRoomTransfer
public import MandelbrotArea.PhysicalRoomPiece
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# Common strict bounds from physical room
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {d₀ α C R a₀ : ℝ}

/-- Uniform Euclidean estimates give uniform window bounds. Neither
the charts nor the depth need to have been chosen in advance. -/
public theorem sizes_of_room (p : 0 < α) (q : 0 < C) :
    ∃ b : Sizes, ∀ {m : ℕ} {x : ℂ} {K U V : Set ℂ}, Room α C m x K U V →
      ‖x‖ < 4 → K ⊆ ball (0:ℂ) 5 → (quad x)^[m+1] 0 ∈ K →
      ∃ ψ φ, ∀ n : ℕ, (∀ j ≤ n, (quad x)^[m+1]^[j] 0 ∈ K) → Strict b m n x ψ φ := by
  obtain ⟨r,w,l,compact⟩ := inner_radius C p
  let A := α/(4*C)
  let b : Sizes := ⟨C*(8*C/α^2)+1,10*C+1,min A (A^2)/2,r,by positivity,by positivity,
    by unfold A; positivity,w,l⟩
  refine ⟨b,?_⟩
  intro m x K U V h z t g
  obtain ⟨ψ,φ,a,u,v⟩ := h.base.frame
  have k := physical_map a.target a.ne
  rw [v] at k
  have m' : (physical m x ∘ φ) 0 ∈ closure U := by
    rw [a.centered]
    exact subset_closure (h.keep g)
  have e := compact (h.diam q) k h.connected m' h.base.returnMap.inside h.outside h.gap
  obtain ⟨i,j,y⟩ := h.normalized p q g a u v
  have lo : b.σ < min A (A^2) := half_lt_self (by unfold A; positivity)
  refine ⟨ψ,φ,fun n o => ⟨a,z,(lo.trans_le (min_le_left _ _)).trans_le i,
    (lo.trans_le (min_le_right _ _)).trans_le j,?_,?_,scale_collar a.ne u e,
    fun j d => scale_visit a.ne u (h.keep (o j d))⟩⟩
  · intro Z hZ
    refine (scale_bound a.ne v h.outside Z hZ).trans_lt ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left y q.le).trans_lt (lt_add_one _)
  · intro Z hZ
    refine (scale_bound a.ne v h.outside Z hZ).trans_lt
      (mul_lt_mul_of_pos_right ?_ (norm_pos_iff.mpr a.ne))
    change C * Metric.diam K < 10*C+1
    linarith only [mul_le_mul_of_nonneg_left (small_diam t) q.le]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows

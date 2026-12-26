module

public import MandelbrotArea.PunctureBasic

/-!
# Connectivity off finitely many punctures and witnesses for a punctured ball
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open Visits.Rescaling.Span

variable {V : Set ℂ} {R : ℝ}

public theorem finiteOff_connected (k : V.Finite) : IsPreconnected Vᶜ :=
  (k.countable.isConnected_compl_of_one_lt_rank (by simp)).2

public theorem punctured_point (p : 0 < R) (b : V ⊆ ball 0 R) :
    (punctured V R).Nonempty := by
  have n : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg p.le]
  exact ⟨R, mem_ball_zero_iff.mpr (n.trans_lt (lt_two_mul_self p)),
    fun h => n.not_lt (mem_ball_zero_iff.mp (b h))⟩

public theorem punctured_outside (p : 0 < R) (V : Set ℂ) :
    (interior (punctured V R)ᶜ).Nonempty := by
  have s : punctured V R ⊆ closedBall (0 : ℂ) (2*R) :=
    fun _ h => ball_subset_closedBall h.1
  refine ⟨((2*R + R : ℝ) : ℂ),
    interior_maximal (compl_subset_compl.mpr s) isClosed_closedBall.isOpen_compl ?_⟩
  have t := add_lt_add_right p (2*R)
  rw [add_zero] at t
  rw [mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real,
    Real.norm_of_nonneg ((mul_pos zero_lt_two p).trans t).le]
  exact t.not_ge

end MandelbrotArea.Periods.Renorm.Coverage.Surface

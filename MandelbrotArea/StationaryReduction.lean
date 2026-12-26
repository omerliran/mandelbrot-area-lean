module

public import MandelbrotArea.StationaryFocus
public import MandelbrotArea.StationaryNearest
public import MandelbrotArea.SheetBasis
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

/-!
# Reduction to configurations with two fixed marks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section
namespace Focus

/-- Failure of the uniform marked estimate gives a sequence of singular
configurations with a second mark at unit distance. -/
public theorem counterexamples (no : ¬ ∃ R : ℝ, 1 < R ∧ Sheets.Regular R) :
    ∃ A : ℕ → Focus, Tendsto (fun i ↦ ‖(A i).μ‖) atTop (𝓝 1) := by
  obtain ⟨δ,dp,good⟩ := Sample.uniform_disks (show (1:ℝ) ≤ 64 by norm_num)
  have make (ε : ℝ) (ep : 0 < ε) : ∃ S : Focus, ‖S.μ‖ < 1 + ε := by
    have n : ¬ Sheets.Regular (min 2 (min (1+δ) (1+ε))) := fun h ↦ no
      ⟨_,lt_min (by norm_num) (lt_min (lt_add_of_pos_right _ dp)
        (lt_add_of_pos_right _ ep)),h⟩
    unfold Sheets.Regular at n
    push Not at n
    obtain ⟨c,z,k,e,lo,hi,sing⟩ := n
    obtain ⟨h,l⟩ := lt_min_iff.mp hi
    obtain ⟨m,b⟩ := lt_min_iff.mp l
    obtain ⟨S,rfl,rfl,t⟩ := sample e lo h.le sing
    rw [← t] at m b
    obtain ⟨j,hj,a,u,n⟩ := S.nearest (good S m)
    exact ⟨⟨S,j,hj,a,u,n⟩,b⟩
  choose A t using fun i : ℕ ↦ make (1/((i:ℝ)+1)) (by positivity)
  have lim : Tendsto (fun i : ℕ ↦ 1 + 1/((i:ℝ)+1)) atTop (𝓝 1) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  exact ⟨A,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun i ↦ (A i).lo.le) (fun i ↦ (t i).le)⟩

public theorem regular (rule : ∀ (A : ℕ → Focus) (U : Ultrafilter ℕ),
    Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ℕ) (𝓝 1) → False) :
    ∃ R : ℝ, 1 < R ∧ Sheets.Regular R := by
  by_contra no
  obtain ⟨A,t⟩ := counterexamples no
  exact rule A (Ultrafilter.of atTop) (t.mono_left (Ultrafilter.of_le _))

end Focus

end
end MandelbrotArea.Periods.Stationary

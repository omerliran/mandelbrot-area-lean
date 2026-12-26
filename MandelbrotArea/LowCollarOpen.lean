module

public import MandelbrotArea.LowCollarBasic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Open neighborhoods obtained by filling a low strip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {U : Set ℂ} {t : ℝ}

public theorem Layout.strip_open (S : Layout Idx) (i : Idx)
    (o : IsOpen U) (a : U ⊆ band 1) : IsOpen (S.strip i '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have nz : deriv (S.strip i) z ≠ 0 :=
    (S.turn i).ordered.project_simple S.cover S.domain (a hz)
  rw [← (S.strip_reg i z (a hz)).hasStrictDerivAt.map_nhds_eq nz]
  exact Filter.image_mem_map (o.mem_nhds hz)

public theorem Layout.pool_open (S : Layout Idx) (i : Idx) (a : 0 < t) (b : t ≤ 1) :
    IsOpen (S.pool i t) := by
  obtain ⟨δ, pos, le, thin⟩ := (S.turn i).thin (S.endLift i).toBank a
  have p := mul_pos zero_lt_two Real.pi_pos
  let r := Real.exp (2 * π * δ)
  have one : 1 < r := Real.one_lt_exp_iff.mpr (mul_pos p pos)
  have port := S.collars.port i
  have sub : ball (0:ℂ) r ⊆ ball 0 (S.radius i) :=
    ball_subset_ball ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left le p.le)).trans port.room)
  have o := chart_open isOpen_ball (port.analytic.mono sub) (port.inj.mono sub)
  have inc : S.chart i '' ball 0 r ⊆ S.pool i t := by
    rintro _ ⟨z, hz, rfl⟩
    rcases le_or_gt ‖z‖ 1 with h | h
    · exact .inl ⟨z, mem_closedBall_zero_iff.mpr h, rfl⟩
    obtain ⟨w, hw, rfl⟩ := wind_band (ε := δ) h (mem_ball_zero_iff.mp hz)
    exact .inr ⟨_, thin hw, (S.turn i).project_adjust S.cover (S.endLift i) (band_thin le hw)⟩
  rw [isOpen_iff_mem_nhds]
  rintro z (hz | hz)
  · exact mem_of_superset (o.mem_nhds (image_mono (closedBall_subset_ball one) hz)) inc
  · exact mem_of_superset ((S.strip_open i (band_open _) (band_thin b)).mem_nhds hz)
      subset_union_right

end MandelbrotArea.Periods.Renorm.Coverage.Surface

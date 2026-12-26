module

public import MandelbrotArea.PhysicalRoomBasic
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
# Relative separation by packing intermediate levels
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

/-- Local control propagates over a connected set of bounded relative
diameter. A function taking the value one cannot drop through too many
levels differing by a factor of eight. -/
public theorem packed_lower (C : ℝ) (p : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ {K : Set ℂ} {H : ℂ → ℝ} {d : ℝ} {x : ℂ}, 0 < d → IsPreconnected K →
        K ⊆ ball 0 (C*d) → ContinuousOn H K → x ∈ K → H x = 1 →
        (∀ z ∈ K, ∀ w ∈ K, dist z w < α*d/2 → H z ≤ 6*H w) →
        ∀ y ∈ K, δ ≤ H y := by
  obtain ⟨J,u⟩ := blocks C (α/2) (half_pos p)
  let c := (1:ℝ)/8
  have t : 0 < c := by norm_num [c]
  have l : c ≤ 1 := by norm_num [c]
  refine ⟨c^J,pow_pos t _,pow_le_one₀ t.le l,?_⟩
  intro K H d x a h b q g v m y j
  let D (i : ℕ) := (fun z : ℂ => z / (d:ℂ)) '' (K ∩ {z | H z ≤ c^i})
  have anti : Antitone D := by
    intro i k e
    exact image_mono (inter_subset_inter_right _ (fun _ l' =>
      le_trans l' (pow_le_pow_of_le_one t.le l e)))
  have sub : D 1 ⊆ closedBall (0:ℂ) C := by
    rintro _ ⟨z,r,rfl⟩
    rw [mem_closedBall_zero_iff,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a]
    exact (div_le_iff₀ a).mpr (mem_ball_zero_iff.mp (b r.1)).le
  obtain ⟨k,_,e,r⟩ := u D anti sub
  by_contra! fail
  obtain ⟨z,kw,eq⟩ := h.intermediate_value j g q (show c^k ∈ Icc (H y) (H x) from
    ⟨fail.le.trans (pow_le_pow_of_le_one t.le l e),v.symm ▸ pow_le_one₀ t.le l⟩)
  obtain ⟨_,⟨w,⟨hw,hf⟩,rfl⟩,dist⟩ := r _ ⟨z,⟨kw,eq.le⟩,rfl⟩
  rw [dist_eq_norm,← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a,
    div_lt_iff₀ a,div_mul_eq_mul_div,← dist_eq_norm] at dist
  have l' := m z kw w hw dist
  rw [eq] at l'
  change H w ≤ c^(k+8) at hf
  rw [pow_add] at hf
  have strict := pow_pos t k
  unfold c at *
  linarith only [l',hf,strict]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows

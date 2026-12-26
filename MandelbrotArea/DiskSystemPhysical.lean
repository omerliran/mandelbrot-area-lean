module

public import MandelbrotArea.DiskSystemWidth
public import MandelbrotArea.DiskSystemCompact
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
# Relative size at every intermediate residue
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}

/-- The diameter at every residue is bounded below at the scale of the
corresponding target chart. The estimate holds through depth n-1. -/
public theorem piece_thick (b : Sizes) : ∃ a : ℝ, 0 < a ∧
    ∀ {m n j i : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {s : ℝ} {G : ℕ → ℂ → ℂ},
      Weak b m n x ψ φ → Slice b s → Legs m x ψ φ G → i ≤ m → 0 < j → j < n →
        a * ‖deriv (G i) 0‖ ≤ Metric.diam (piece m x ψ φ s G i j) := by
  obtain ⟨d,pos,far⟩ := coords_thick b
  obtain ⟨C,lo,un⟩ := disk_uniform _ (pow_pos b.inner 2) b.small
  have p := zero_lt_one.trans_le lo
  refine ⟨d/C,div_pos pos p,?_⟩
  intro m n j i x ψ φ s G h w v r l q
  obtain ⟨z,t,u,e,k⟩ := far h w l q
  have d' := (un (v.chart i r) z (h.coords_small l t) u (h.coords_small l e)).2
  have g := dist_le_diam_of_mem (v.piece_compact h w r j).isBounded
    (mem_image_of_mem (G i) t) (mem_image_of_mem (G i) e)
  rw [div_mul_eq_mul_div,div_le_iff₀' p,mul_comm d]
  exact ((mul_le_mul_of_nonneg_left k (norm_nonneg _)).trans d').trans
    (mul_le_mul_of_nonneg_left g p.le)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows

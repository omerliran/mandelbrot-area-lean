module

public import MandelbrotArea.DiskSystemLayer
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
# Target chart coordinates of the successive return disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}

/-- All later pulls have target coordinates uniformly inside the disk. -/
public lemma Weak.coords_small (h : Weak b m n x ψ φ) (p : 0 < j) :
    coords m x ψ φ s j ⊆ closedBall 0 (b.r^2) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  intro z q
  have u : φ z ∈ layer m x ψ φ s (j+1) := q.2
  obtain ⟨a,t,e⟩ := h.collar u.1
  rwa [h.base.target.bij.injOn (b.small_disk t) q.1 e] at t

public lemma Weak.coords_anti (h : Weak b m n x ψ φ) (w : Slice b s) :
    Antitone (coords m x ψ φ s) :=
  fun _ _ u => inter_subset_inter_right _ (preimage_mono (h.layer_anti w u))

public lemma Weak.coords_image (h : Weak b m n x ψ φ) (w : Slice b s) (j : ℕ) :
    φ '' coords m x ψ φ s j = layer m x ψ φ s j := by
  refine Subset.antisymm (image_subset_iff.mpr (fun _ l => l.2)) ?_
  intro z t
  obtain ⟨a,d,rfl⟩ := h.layer_target w j t
  exact ⟨a,⟨d,t⟩,rfl⟩

public lemma Weak.target_upper (h : Weak b m n x ψ φ) : ‖deriv φ 0‖ ≤ 2*b.L := by
  have sub : closedBall (0:ℂ) (1/2 : ℝ) ⊆ disk := closedBall_subset_ball (by norm_num)
  have le := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (show (0:ℝ) < 1/2 by norm_num) (h.base.target.analytic.differentiableOn.diffContOnCl_ball sub)
    (fun _ q => h.bounded _ (h.base.target.bij.mapsTo (sub (sphere_subset_closedBall q))))
  linarith only [le]

public lemma Legs.pos (v : Legs m x ψ φ G) (p : i ≤ m) : 0 < ‖deriv (G i) 0‖ := by
  have u := v.chart _ p
  exact norm_pos_iff.mpr (u.bij.injOn.deriv_ne_zero isOpen_ball Charts.center_mem
    (u.analytic _ Charts.center_mem))

public lemma Weak.piece_anti (h : Weak b m n x ψ φ) (w : Slice b s)
    (G : ℕ → ℂ → ℂ) (i : ℕ) : Antitone (piece m x ψ φ s G i) := by
  intro j k q
  exact image_mono (h.coords_anti w q)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows

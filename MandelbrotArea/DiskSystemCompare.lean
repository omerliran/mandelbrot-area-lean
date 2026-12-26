module

public import MandelbrotArea.DiskSystemPhysical
public import MandelbrotArea.DiskSystemPack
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
# One bounded choice of depth for an entire return cycle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}

/-- Every point of the outer set lies within a specified fraction
of the inner diameter of a point of the inner set. -/
@[expose] public def Nearer (r : ℝ) (D E : Set ℂ) : Prop :=
  ∀ z ∈ D, ∃ w ∈ E, dist z w < r * Metric.diam E

/-- If the relative error is small the diameter cannot fall by half. -/
public lemma Nearer.diam (h : Nearer r D E) (l : r ≤ 1/2) (w : Bornology.IsBounded E) :
    Metric.diam D ≤ 2 * Metric.diam E := by
  refine diam_le_of_forall_dist_le (mul_nonneg (by norm_num) diam_nonneg) ?_
  intro z t y u
  obtain ⟨a,g,p⟩ := h z t
  obtain ⟨b',k,q⟩ := h y u
  have aa := dist_le_diam_of_mem w g k
  have ab := mul_le_mul_of_nonneg_right l (diam_nonneg (s := E))
  rw [dist_comm y b'] at q
  linarith only [p,q,aa,ab,dist_triangle z a y,dist_triangle a b' y]

/-- One depth is good for eight consecutive turns at every residue.
The upper bound on the search depends only on the weak chart bounds
and the requested relative error. -/
public theorem common_block (b : Sizes) (r : ℝ) (u : 0 < r) :
    ∃ J : ℕ, ∀ {m n : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {s : ℝ},
      Weak b m n x ψ φ → Slice b s → J + 8 < n →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ J ∧ ∀ G, Legs m x ψ φ G → ∀ i ≤ m, ∀ j, k ≤ j → j ≤ k+8 →
        Nearer r (piece m x ψ φ s G i k) (piece m x ψ φ s G i j) := by
  obtain ⟨d,pos,far⟩ := piece_thick b
  obtain ⟨C,lo,un⟩ := disk_uniform _ (pow_pos b.inner 2) b.small
  have p := zero_lt_one.trans_le lo
  obtain ⟨J,t⟩ := blocks (b.r^2) (r*d/C) (by positivity)
  refine ⟨J,?_⟩
  intro m n x ψ φ s h w limit
  obtain ⟨k,ka,kb,v⟩ := t _ (h.coords_anti w) (h.coords_small (by decide))
  refine ⟨k,ka,kb,?_⟩
  intro G a i q j e f
  rintro _ ⟨z,g,rfl⟩
  obtain ⟨y,l,near⟩ := v z g
  have m' := h.coords_anti w f l
  refine ⟨G i y,mem_image_of_mem _ m',?_⟩
  have b' := far h w a q (show 0 < j by omega) (by omega)
  have d' := a.pos q
  apply lt_of_le_of_lt (un (a.chart i q) z (h.coords_small ka g)
    y (h.coords_small (by omega) m')).1
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left b' u.le)
  have s' := mul_lt_mul_of_pos_right ((lt_div_iff₀' p).mp near) d'
  linarith only [s']

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows

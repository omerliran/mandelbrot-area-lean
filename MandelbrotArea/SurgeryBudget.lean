module

public import MandelbrotArea.SurgeryCuts
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A weighted area estimate for every retained family of encounters
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

variable {Q : Cuts} {d : Step}

public lemma price_nonneg (p : 0 < R) (q : 0 < τ) : 0 ≤ price c R τ i := by
  unfold price
  positivity

public lemma Entry.product (e : Entry c R τ L n S i d) (p : 0 < R) :
    price c R τ i * d.margin^2 = 1024 * d.mass R τ * d.width R :=
  e.visit.chart.product p e.visit.inside e.visit.here

public lemma Entry.margin_pos (e : Entry c R τ L n S i d) : 0 < d.margin :=
  sub_pos.mpr (mem_ball_zero_iff.mp e.visit.inside)

public lemma Entry.split (e : Entry c R τ L n S i d) (p : 0 < R) :
    price c R τ i * d.margin^2 ≤ 512 * ((d.mass R τ)^2 + (d.width R)^2) := by
  rw [e.product p]
  linarith only [sq_nonneg (d.mass R τ - d.width R)]

@[expose] public def Cuts.cost (Q : Cuts) (c : ℂ) (R τ : ℝ) :=
  Q.sum (fun i d ↦ price c R τ i * d.margin^2)

public lemma History.account (b : History c R τ L n S i f Q) :
    Account c R τ i (Q.sum (fun _ d ↦ (d.mass R τ)^2)) :=
  ⟨Q.indices,(fun j ↦ (Q.data j).source),(fun j ↦ (Q.data j).mark),
    fun j a ↦ ⟨b.earlier j a,(b.entries j a).paid⟩,rfl⟩

public lemma History.widths (b : History c R τ L n S i f Q) :
    Q.sum (fun _ d ↦ (d.width R)^2) ≤ 1048576 :=
  le_trans (le_add_of_nonneg_right (area_nn f R)) b.area

/-- A single bound independent of period, scale, threshold and number of cuts.
The marks need not be separated as points of the normalized disk. -/
public theorem History.cost (b : History c R τ L n S i f Q) (p : 0 < R) (u : Budget C) :
    Q.cost c R τ ≤ 512 * (C + 1048576) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (u.2 b.account) b.widths)
    (by norm_num : (0:ℝ) ≤ 512))
  unfold Cuts.cost Cuts.sum
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun j m ↦ (b.entries j m).split p

public theorem History.margins (b : History c R τ L n S i f Q) (p : 0 < R) (u : Budget C) :
    L * Q.sum (fun _ d ↦ d.margin^2) ≤ 512 * (C + 1048576) := by
  refine le_trans ?_ (b.cost p u)
  unfold Cuts.cost Cuts.sum
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j m ↦
    mul_le_mul_of_nonneg_right (b.entries j m).expensive (sq_nonneg _)

/-- Raising the threshold for cutting makes the relative loss as small as desired. -/
public lemma History.retain (b : History c R τ L n S i f Q) (p : 0 < R) (u : Budget C)
    (l : 0 < L) :
    L * (1024 * R - ‖deriv f 0‖) ≤ R * limit C := by
  have t := mul_le_mul_of_nonneg_left b.loss l.le
  have h := mul_le_mul_of_nonneg_left (b.margins p u) p.le
  unfold limit
  linarith only [t,h]

public theorem History.depth (b : History c R τ L n S i f Q) (p : 0 < R) (u : Budget C)
    (l : limit C ≤ L) : 1023 * R ≤ ‖deriv f 0‖ := by
  have q := (limit_pos u).trans_le l
  apply le_of_mul_le_mul_left _ q
  linarith only [b.retain p u q,mul_le_mul_of_nonneg_left l p.le]

/-- Removed physical disks are pairwise disjoint in the target plane. -/
public lemma History.disjoint (b : History c R τ L n S i f Q) :
    (Q.indices : Set ℕ).PairwiseDisjoint (fun j ↦
      ball (critical j c) (Univalent.Cut.radius (Q.data j).target (Q.data j).mark)) := by
  have h (j) (m : j ∈ Q.indices) := b.entries j m
  have t (j) (m : j ∈ Q.indices) := (h j m).visit
  have d (j) (m : j ∈ Q.indices) := (h j m).trim.removed
    (t j m).chart.target (mem_ball_zero_iff.mp (t j m).inside)
  have f (j) (m : j ∈ Q.indices) (k) (a : k ∈ Q.indices) (l : j < k) :
      Disjoint (ball (critical j c) (Univalent.Cut.radius (Q.data j).target (Q.data j).mark))
        (ball (critical k c) (Univalent.Cut.radius (Q.data k).target (Q.data k).mark)) := by
    rw [(t j m).chart.critical_value (t j m).inside (t j m).here,
      (t k a).chart.critical_value (t k a).inside (t k a).here]
    exact (d j m).1.symm.mono_right
      ((subset_union_right.trans (d k a).2).trans (b.nested j m k a l))
  intro j m k a u
  rcases lt_or_gt_of_ne u with u|u
  · exact f _ m _ a u
  exact (f _ a _ m u).symm

end
end MandelbrotArea.Periods.Surgery

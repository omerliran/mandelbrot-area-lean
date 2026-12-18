module

public import MandelbrotArea.SurgeryBarrierFactorization
public import MandelbrotArea.DistortionWhole
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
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
# The weighted radial projection bound for all contributing centers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Barrier

open Visits

variable {u d e K α β' : ℝ} {Q : ℝ → ℂ} {Z : List ℝ}
  {F G : ℂ → ℂ}

open Sublevel

open scoped Classical

/-- Exactly the centers inside the selected component that contribute
a zero of the indicated dynamical derivative. -/
@[expose] public def roots (c : ℂ) (n : ℕ) (B : ℝ) :=
  (Cluster.cutoff n).filter fun V ↦ (central V).val ∈ Sublevel.piece c n B

@[expose] public def ratio (c : ℂ) (n : ℕ) (B : ℝ) (V : ↑components) :=
  radius (Sublevel.piece c n B) (central V).val / dist c (central V).val

public lemma mem_roots : V ∈ roots c n B ↔
    period V ≤ n ∧ (central V).val ∈ Sublevel.piece c n B := by
  rw [roots,Finset.mem_filter,Cluster.mem_cutoff]

public lemma ratio_pos (s : c ∉ attracting) (h : V ∈ roots c n B) : 0 < ratio c n B V := by
  obtain ⟨p,j⟩ := mem_roots.mp h
  have k := Sublevel.region c ((period_pos V).trans_le p) ((norm_nonneg _).trans_lt (Sublevel.piece_lt j))
  exact div_pos (radius_pos k.op k.bounded j) (center_dist_pos s V)

public lemma derivative (c : ℂ) (p : 0 < n) (v : 0 < B) :
    LevelSet (Sublevel.piece c n B) (fun z ↦ dyn z n) B :=
  ⟨Sublevel.region c p v,fun z _ ↦ dyn_analytic z n,fun _ m ↦ Sublevel.piece_lt m⟩

public theorem radial (s : c ∉ attracting) (p : 0 < n) (v : ‖dyn c n‖ < B) :
    B ≤ (∏ V ∈ roots c n B, price (ratio c n B V)^(n/period V)) * ‖dyn c n‖ := by
  have e (V) (h : V ∈ Cluster.cutoff n) : dyn (central V).val n = 0 :=
    Tower.center_zero (Cluster.mem_cutoff.mp h)
  have k : dyn c n ≠ 0 := dyn_before_return (fun i _ ↦ Distortion.noncentral s i)
  have t := (derivative c p ((norm_nonneg _).trans_lt v)).product
    (Sublevel.piece_mem v) k (Cluster.cutoff n) (fun V ↦ (central V).val) (fun V ↦ n/period V) e
    (Distortion.whole s le_rfl)
  rw [roots,Finset.prod_filter]
  convert t using 2
  apply Finset.prod_congr rfl
  intro V _
  split
  · rfl
  next y =>
    have r : radius (Sublevel.piece c n B) (central V).val = 0 := infDist_zero_of_mem y
    simp [r,price]

end Barrier

end
end MandelbrotArea.Periods.Surgery

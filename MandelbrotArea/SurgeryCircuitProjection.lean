module

public import MandelbrotArea.SurgeryCircuitDisk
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
# From scalar derivative drop and local degree to a large parameter disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Circuit

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Cluster
open scoped Classical
variable {H : ↑components} {I W₀ : Finset (↑components)}

public lemma price_bound (h : 0 ≤ t) (j : 1 ≤ L) (u : t ≤ 2*L) :
    Barrier.price t ≤ 12*L := by
  have v := Real.sqrt_le_sqrt (show t ≤ 1+t by linarith)
  calc
    Barrier.price t ≤ (2*Real.sqrt (1+t))^2 := by
      unfold Barrier.price
      exact pow_le_pow_left₀ (by positivity) (by linarith only [v]) _
    _ = 4*(1+t) := by rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
    _ ≤ _ := by linarith only [u,j]

public lemma radial_ratio (s : c ∉ attracting) (p : 0 < n) (j : 1 ≤ L)
    (u : mass n (Barrier.roots c n B) ≤ m)
    (w : (12*L)^m * ‖dyn c n‖ < B) :
    ∃ V ∈ Barrier.roots c n B, 2*L < Barrier.ratio c n B V := by
  have y : 1 ≤ 12*L := by linarith only [j]
  have v := (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ y)).trans_lt w
  by_contra! e
  apply w.not_ge
  apply (Barrier.radial s p v).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply le_trans _ (pow_le_pow_right₀ y u)
  rw [Cluster.mass,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (sq_nonneg _) _)
  intro V h
  exact pow_le_pow_left₀ (sq_nonneg _)
    (price_bound (Barrier.ratio_pos s h).le j (e V h)) _

public theorem radial_disk (s : c ∉ attracting) (h : Nearest c n H) (j : 1 ≤ L)
    (u : mass n (Barrier.roots c n B) ≤ m)
    (w : (12*L)^m * ‖dyn c n‖ < B) :
    closedBall c (L * dist c (central H).val) ⊆ Sublevel.piece c n B := by
  obtain ⟨V,t,y⟩ := radial_ratio s ((period_pos H).trans_le h.1) j u w
  have p := center_dist_pos s V
  rw [Barrier.ratio,lt_div_iff₀ p] at y
  have a := h.2 V (Barrier.mem_roots.mp t).1
  intro x v
  apply Barrier.radius_disk _ (central V).val
  rw [mem_ball]
  apply lt_of_le_of_lt (dist_triangle x c (central V).val)
  have b := (mem_closedBall.mp v).trans (mul_le_mul_of_nonneg_left a (zero_le_one.trans j))
  linarith only [y,b,le_mul_of_one_le_left p.le j]

end Circuit

end
end MandelbrotArea.Periods.Surgery

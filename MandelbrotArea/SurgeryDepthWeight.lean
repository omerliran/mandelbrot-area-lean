module

public import MandelbrotArea.SurgeryDepthShift
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# An adaptive depth estimate on a disk without low-period centers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Depth

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture


public lemma split (p : 0 < q) (a : q ≤ n) :
    ∃ k : ℕ, (5*k+1)*q ≤ n ∧ n+1 ≤ (5*k+6)*q := by
  let k := (n/q-1)/5
  have b : 0 < n/q := Nat.div_pos a p
  have y : 5*k ≤ n/q-1 := Nat.mul_div_le _ _
  have v : n/q-1 < 5*(k+1) := Nat.lt_mul_div_succ _ (by decide)
  refine ⟨k,(Nat.le_div_iff_mul_le p).mp (by omega),?_⟩
  exact (Nat.div_lt_iff_lt_mul p).mp (by omega)

public theorem weight (G : ↑components) (w : ‖z‖ < 1) (l : 1/2 ≤ ‖z‖)
    (p : 0 < R) (u : 0 ≤ s) (v : s ≤ 1/10000)
    (h : Schottky.clear (Dirichlet.g G z) R n)
    (t : c ∉ attracting) (q : dist c (Dirichlet.g G z) ≤ s*safe R) :
    (n+1:ℝ)*(1-‖z‖) ≤ (326+500000*s*(1-Real.log (1-‖z‖)))*period G := by
  have j := Real.log_nonpos (sub_nonneg.mpr w.le) (sub_le_self 1 (norm_nonneg z))
  have y : 0 ≤ 500000*s*(1-Real.log (1-‖z‖)) :=
    mul_nonneg (by positivity) (by linarith only [j])
  rcases lt_or_ge n (period G) with a|a
  · apply (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ n+1)
      (sub_le_self 1 (norm_nonneg z))).trans
    exact (show n+1 ≤ (period G:ℝ) by exact_mod_cast a).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [y]))
  obtain ⟨k,b,r⟩ := split (period_pos G) a
  have x : n+1 ≤ (5*(k:ℝ)+6)*period G := by exact_mod_cast r
  have e := arm G w l p u v h b t q
  apply (mul_le_mul_of_nonneg_right x (sub_nonneg.mpr w.le)).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by linarith only [l,e]) (Nat.cast_nonneg _)

end Depth

end
end MandelbrotArea.Periods.Surgery

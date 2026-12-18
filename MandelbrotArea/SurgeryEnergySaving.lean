module

public import MandelbrotArea.SurgeryEnergyCost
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
# An explicit contact test with no angular loss in the radial costs
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Energy

open Visits Layer
open scoped Classical ComplexConjugate
open Crowd

variable {H G : ↑components} {I J : Finset (↑components)} {D d α : ℝ}


public lemma bill_bound (s : c ∉ attracting) (p : 0 < ε) (q : ε ≤ 1/2)
    (v : J ⊆ Circuit.near c n D) (C R : ℝ) :
    bill c C n R D (1-ε) J (-Real.log ε) ≤
      costSum c C n R D J + ε * (Layer.mass n J)^2 := by
  have w := Finset.sum_le_sum (s:=J) (fun H h ↦ mul_le_mul_of_nonneg_left
    (price_bound (C:=C) (R:=R) s p q v h) (times_nonneg n H))
  apply w.trans_eq
  simp only [mul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_mul _ _ (ε*Layer.mass n J),costSum]
  simp only [mul_add,Finset.sum_add_distrib,Layer.mass]
  ring

public theorem saving_contact (s : c ∉ attracting) (a : 1 ≤ C) (m : Low c C n)
    (b : D ≤ R) (p : 0 < ε) (q : ε ≤ 1/2) (v : J ⊆ Circuit.near c n D) (y : J.Nonempty)
    (S : Finset ℕ)
    (e : costSum c C n R D J + ε * (Layer.mass n J)^2 ≤ saving c n D (1-ε) J S) :
    ∃ H ∈ J, dist c (central H).val * jac H ≤ C / ε := by
  have z := moment_contact s a m b (by linarith only [q]) (by linarith only [p]) v y S
    ((bill_bound s p q v C R).trans e)
  rwa [Real.exp_neg,Real.exp_log p,← div_eq_mul_inv] at z

public theorem obstruction (s : c ∉ attracting) (a : 1 ≤ C) (f : ¬Ample c)
    (p : 0 < ε) (q : ε ≤ 1/2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, Low c C n → ∀ D, D ≤ δ → ∀ R, D ≤ R →
      ∀ J, J ⊆ Circuit.near c n D → J.Nonempty → ∀ S,
        saving c n D (1-ε) J S < costSum c C n R D J + ε * (Layer.mass n J)^2 := by
  obtain ⟨δ,r,h⟩ := Terminal.cost_near f s (div_pos (one_pos.trans_le a) p)
  refine ⟨δ,r,fun n m D l R b J v y S ↦ lt_of_not_ge fun e ↦ ?_⟩
  obtain ⟨H,t,w⟩ := saving_contact s a m b p q v y S e
  exact (h H (by rw [mem_closedBall,dist_comm]; exact (Circuit.mem_near.mp (v t)).2.trans l)).not_ge w

end Energy

end
end MandelbrotArea.Periods.Surgery

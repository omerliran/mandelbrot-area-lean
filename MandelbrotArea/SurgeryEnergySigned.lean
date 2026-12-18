module

public import MandelbrotArea.SurgeryEnergyFull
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
# Signed comparison with unmodified multiplicities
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


@[expose] public def pairLog (c : ℂ) (n : ℕ) (H G : ↑components) :=
  times n G * Real.log (dist (central H).val (central G).val / dist c (central G).val)

public lemma pair_le (u : c ∉ attracting) (n : ℕ) (H G : ↑components) :
    pairLog c n H G ≤ Crowd.charge c n (dist c (central H).val) G := by
  by_cases h : H = G
  · subst G
    simpa only [pairLog,dist_self,zero_div,Real.log_zero,mul_zero] using
      charge_nonneg c n (dist_nonneg (x:=c) (y:=(central H).val)) H
  have d := dist_pos.mpr (Cluster.central_separate h)
  have p := div_pos d (center_dist_pos u G)
  apply Real.exp_le_exp.mp
  rw [pairLog,times,Real.exp_nat_mul,Real.exp_log p]
  exact charge_power u (dist_comm _ _).le le_rfl

public lemma exp_pair (u : c ∉ attracting) (n : ℕ) (H : ↑components) (I : Finset (↑components)) :
    Real.exp (∑ G ∈ I.erase H, pairLog c n H G) =
      ‖Cluster.block c n (I.erase H) (central H)‖ := by
  rw [Real.exp_sum,Cluster.block,norm_prod]
  apply Finset.prod_congr rfl
  intro G v
  have d := dist_pos.mpr (Cluster.central_separate (Finset.mem_erase.mp v).1.symm)
  rw [pairLog,times,Real.exp_nat_mul,Real.exp_log (div_pos d (center_dist_pos u G)),
    Cluster.piece_norm]

public theorem signed (u : c ∉ attracting) (a : 1 ≤ C) (m : Low c C n)
    (t : period H ≤ n) (v : dist c (central H).val ≤ R) :
    times n H * Real.log (dist c (central H).val * jac H) ≤
      Real.log C + Layer.loss c C n R (dist c (central H).val) +
        Real.log ((((n%period H:ℕ):ℝ)+1)^3) +
          ∑ G ∈ (Layer.disk c n R).erase H, pairLog c n H G := by
  have p := center_dist_pos u H
  have w : H ∈ Circuit.near c n (8*R) :=
    Circuit.mem_near.mpr ⟨t,by linarith only [v,p]⟩
  apply Real.exp_le_exp.mp
  rw [times,Real.exp_nat_mul,Real.exp_log (mul_pos p (jac_pos _)),Real.exp_add,
    Real.exp_add,Real.exp_add,Real.exp_log (one_pos.trans_le a),Real.exp_log (by positivity),
    exp_pair u,Layer.disk]
  apply (le_mul_of_one_le_right (pow_nonneg (mul_pos p (jac_pos _)).le (n/period H))
    (prefix_cost H n)).trans
  rw [mul_left_comm _ (_^3) _,full u w]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (exterior u a m t v) (norm_nonneg _)) (by positivity)).trans_eq
  ring

end Energy

end
end MandelbrotArea.Periods.Surgery

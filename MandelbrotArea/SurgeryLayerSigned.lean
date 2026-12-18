module

public import MandelbrotArea.SurgeryLayerOuter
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
# A signed local bound, retaining all negative pair terms
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Layer

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {I J : Finset (↑components)} {D d : ℝ}


@[expose] public def term (c : ℂ) (n : ℕ) (H G : ↑components) :=
  (Cluster.weight n H G:ℝ) * Real.log
    (dist (central H).val (central G).val / dist c (central G).val)

@[expose] public def sum (c : ℂ) (n : ℕ) (H : ↑components) (I : Finset (↑components)) :=
  ∑ G ∈ I.erase H, term c n H G

public lemma exp_sum (u : c ∉ attracting) (n : ℕ) (H : ↑components) (I : Finset (↑components)) :
    Real.exp (sum c n H I) = Cluster.influence c n H (I.erase H) := by
  rw [sum,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro G v
  have d := dist_pos.mpr (Cluster.central_separate (Finset.mem_erase.mp v).1.symm)
  rw [term,Real.exp_nat_mul,Real.exp_log (div_pos d (center_dist_pos u G))]

public theorem signed (u : c ∉ attracting) (a : 1 ≤ C) (m : Low c C n)
    (t : period H ≤ n) (v : dist c (central H).val ≤ R) :
    times n H * Real.log (dist c (central H).val * jac H) ≤
      Real.log C + loss c C n R (dist c (central H).val) + sum c n H (disk c n R) := by
  have p := center_dist_pos u H
  have w : H ∈ Circuit.near c n (8*R) :=
    Circuit.mem_near.mpr ⟨t,by linarith only [v,p]⟩
  apply Real.exp_le_exp.mp
  rw [times,Real.exp_nat_mul,Real.exp_log (mul_pos p (jac_pos _)),
    Circuit.local_identity u w,Real.exp_add,Real.exp_add,Real.exp_log (one_pos.trans_le a),
    exp_sum u,disk,mul_comm (C * _)]
  apply mul_le_mul_of_nonneg_left (outer u a m (Nat.mod_le _ _) t v)
  rw [← exp_sum u]
  exact (Real.exp_pos _).le

public theorem contact (u : c ∉ attracting) (a : 1 ≤ C) (m : Low c C n)
    (t : period H ≤ n) (v : dist c (central H).val ≤ R)
    (z : loss c C n R (dist c (central H).val) + sum c n H (disk c n R) ≤ A * times n H) :
    dist c (central H).val * jac H ≤ C * Real.exp A := by
  have k := times_one t
  have w := signed u a m t v
  have p := one_pos.trans_le a
  rw [← Real.log_le_log_iff (mul_pos (center_dist_pos u H) (jac_pos H)) (by positivity),
    Real.log_mul p.ne' (Real.exp_pos _).ne',Real.log_exp]
  apply le_of_mul_le_mul_left _ (one_pos.trans_le k)
  linarith only [w,z,le_mul_of_one_le_left (Real.log_nonneg a) k]

end Layer

end
end MandelbrotArea.Periods.Surgery

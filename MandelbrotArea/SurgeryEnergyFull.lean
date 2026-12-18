module

public import MandelbrotArea.SurgeryEnergyPair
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
# Paying for an arbitrary prefix without changing any local multiplicities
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


public lemma full (u : c ∉ attracting) (h : H ∈ Circuit.near c n R) :
    (dist c (central H).val * jac H)^(n/period H) * ‖dyn (central H) (n%period H)‖ =
      ‖Cluster.block c n ((Circuit.near c n R).erase H) (central H)‖ *
      ‖Crowd.outside c n n R (central H)‖ := by
  have z : Cluster.piece c (n%period H) H (central H) = 1 := by
    rw [Cluster.piece,Nat.div_eq_of_lt (Nat.mod_lt n (period_pos H)),pow_zero]
  have k : Cluster.block c (n%period H) (Circuit.near c n R) (central H) =
      Cluster.block c (n%period H) ((Circuit.near c n R).erase H) (central H) := by
    rw [Cluster.block,← Finset.mul_prod_erase _ _ h,z,one_mul]
    rfl
  rw [Circuit.local_identity u h,Crowd.split u (Nat.mod_le _ _) R,k,norm_mul,
    Cluster.cancel c n H _,Crowd.outside_ratio (Nat.mod_le _ _),norm_mul]
  ring

public lemma prefix_cost (H : ↑components) (n : ℕ) :
    1 ≤ (((n%period H:ℕ):ℝ)+1)^3 * ‖dyn (central H) (n%period H)‖ := by
  have z := cubic_interior H (z:=0) (by simp) (n%period H)
  rw [Nat.div_eq_of_lt (Nat.mod_lt n (period_pos H)),pow_zero,
    show Dirichlet.g H 0 = (central H).val from (inverseBranch _).center] at z
  exact z

public lemma exterior (s : c ∉ attracting) (a : 1 ≤ C) (m : Low c C n)
    (t : period H ≤ n) (v : dist c (central H).val ≤ R) :
    ‖Crowd.outside c n n (8*R) (central H)‖ ≤
      C * Real.exp (Layer.loss c C n R (dist c (central H).val)) := by
  have p := (center_dist_pos s _).trans_le v
  have u := geometry (C:=C) s p t v le_rfl
  have l := cost_log c C n R
  have b := cost_one c C n R
  let K := 10^14 * cost c C n R
  have k : K * (dist c (central H).val / R) * R = K * dist c (central H).val := by
    rw [mul_assoc,div_mul_cancel₀ _ p.ne']
  have w := Layer.shift (x:=c) u s a (le_refl n) (by linarith only [b,l]) k v
    (by rw [dist_self]; exact dist_nonneg) rfl (by rw [outside_base s]; exact m.bounded)
  rw [outside_base s,show (2:ℝ)*(4*R) = 8*R by ring] at w
  apply w.trans
  rw [mul_comm C]
  have g : 0 ≤ K := by unfold K; linarith only [b]
  exact mul_le_mul (Real.exp_le_exp.mpr (by
    rw [Layer.loss,mul_assoc (528:ℝ)]
    change 264 * (K * _) ≤ 528 * (K * _)
    linarith only [mul_nonneg g (div_nonneg (dist_nonneg (x:=c) (y:=(central H).val)) p.le)]))
    m.bounded (norm_nonneg _) (Real.exp_pos _).le

end Energy

end
end MandelbrotArea.Periods.Surgery

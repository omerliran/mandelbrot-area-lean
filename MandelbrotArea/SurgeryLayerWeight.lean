module

public import MandelbrotArea.SurgeryLayerSigned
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
# Every other nearby center retains at least half its multiplicity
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


public lemma half (t : period H ≤ n) (G : ↑components) :
    times n G ≤ 2 * (Cluster.weight n H G:ℝ) := by
  have A := Nat.mod_lt n (period_pos H)
  have T := Nat.mod_add_div n (period H)
  have q : period H ≤ period H * (n / period H) :=
    Nat.le_mul_of_pos_right _ (Nat.div_pos t (period_pos H))
  have y := (Nat.div_mul_le_self (n % period H) (period G))
  have z : 2 * ((n % period H) / period G) ≤ n / period G := by
    rw [Nat.le_div_iff_mul_le (period_pos G),mul_assoc]
    omega
  unfold times Cluster.weight
  exact_mod_cast (show n/period G ≤ 2 * (n/period G - (n%period H)/period G) by omega)

public lemma term_le (u : c ∉ attracting) (n : ℕ) (H G : ↑components) :
    term c n H G ≤ charge c n (dist c (central H).val) G := by
  by_cases h : H = G
  · subst G
    simpa only [term,dist_self,zero_div,Real.log_zero,mul_zero] using
      charge_nonneg c n (dist_nonneg (x:=c) (y:=(central H).val)) H
  have d := dist_pos.mpr (Cluster.central_separate h)
  have p := div_pos d (center_dist_pos u G)
  apply Real.exp_le_exp.mp
  rw [term,Real.exp_nat_mul,Real.exp_log p]
  exact charge_power u (dist_comm _ _).le (Nat.sub_le _ _)

public lemma close (u : c ∉ attracting) (t : period H ≤ n) (m : 0 ≤ M) (h : H ≠ G)
    (q : dist (central H).val (central G).val ≤ Real.exp (-(2*M))*dist c (central G).val) :
    term c n H G ≤ -M * times n G := by
  have d := dist_pos.mpr (Cluster.central_separate h)
  have p := center_dist_pos u G
  have k := (Real.log_le_iff_le_exp (div_pos d p)).mpr ((div_le_iff₀ p).mpr q)
  rw [term]
  linarith only [mul_le_mul_of_nonneg_left k
    (Nat.cast_nonneg (α:=ℝ) (Cluster.weight n H G)),mul_le_mul_of_nonneg_left (half t G) m]

end Layer

end
end MandelbrotArea.Periods.Surgery

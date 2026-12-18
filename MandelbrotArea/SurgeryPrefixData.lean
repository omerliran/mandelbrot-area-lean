module

public import MandelbrotArea.SurgeryPrefixFactor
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
# Record data for a center with a prescribed radial margin
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Prefix

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open RayProduct

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}


public structure Data (c : ℂ) (n : ℕ) (H : ↑components) (C R T A : ℝ) : Prop where
  support : Strip.Local c n R A
  large : 1 ≤ C
  record_bound : Low c C n
  period_bound : period H ≤ n
  scale : 1 ≤ T
  margin : R ≤ T*(R-dist c (central H).val)

@[expose] public def cost (c : ℂ) (n : ℕ) (C R T A : ℝ) :=
  64*T^2*Strip.budget c n R C T A

namespace Data
variable (u₀ : Data c n H C R T A)
include u₀

public lemma positive : 0 < T := one_pos.trans_le u₀.scale

public lemma outside : c ∉ attracting := u₀.support.outside

public lemma closer : dist c (central H).val < R :=
  sub_pos.mp (pos_of_mul_pos_right (u₀.support.pos.trans_le u₀.margin) u₀.positive.le)

public lemma mem : H ∈ Circuit.near c n R :=
  Circuit.mem_near.mpr ⟨u₀.period_bound,u₀.closer.le⟩

public lemma mass_nonneg : 0 ≤ Strip.mass c n R :=
  total_nonneg c n u₀.support.pos.le _

public lemma base : 1+Real.log C+Strip.mass c n R ≤ Strip.budget c n R C T A := by
  have p := u₀.positive
  have q := one_pos.trans_le u₀.support.large
  have v : C ≤ ((n:ℝ)+1)^3*C := le_mul_of_one_le_left (zero_le_one.trans u₀.large)
    (one_le_pow₀ (by simp))
  unfold Strip.budget
  exact (add_le_add_left (add_le_add_right (Real.log_le_log
    (one_pos.trans_le u₀.large) v) _) _).trans (le_add_of_nonneg_right (by positivity))

public lemma one : 1 ≤ Strip.budget c n R C T A := by
  linarith only [u₀.base,Real.log_nonneg u₀.large,u₀.mass_nonneg]

public lemma cost_pos : 0 < cost c n C R T A :=
  mul_pos (mul_pos (by norm_num) (sq_pos_of_pos u₀.positive)) (one_pos.trans_le u₀.one)

public lemma influence :
    Cluster.influence c n H ((Circuit.near c n R).erase H) ≤
      Real.exp (Strip.mass c n R) *
      ‖Cluster.block c (complete n H) ((Circuit.near c n R).erase H) (central H).val‖ := by
  have b : total c n R ((Circuit.near c n R).erase H) ≤ Strip.mass c n R :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun V _ _ ↦ charge_nonneg _ _ u₀.support.pos.le V)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr b) (norm_nonneg _))
  rw [Cluster.influence,Cluster.block,norm_prod,total,Real.exp_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
  intro G _
  rw [Cluster.piece_norm]
  have j : Cluster.weight n H G - complete n H/period G ≤ n/period G :=
    (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have k := charge_power (G:=G) u₀.outside ((dist_comm _ _).le.trans u₀.closer.le) j
  have v := mul_le_mul_of_nonneg_right k
    (by positivity : 0 ≤ (dist (central H).val (central G).val/dist c (central G).val)^
      (complete n H/period G))
  rwa [← pow_add,Nat.sub_add_cancel (complete_weight _ _ _)] at v

end Data

end Prefix

end
end MandelbrotArea.Periods.Surgery

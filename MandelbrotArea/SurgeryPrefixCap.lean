module

public import MandelbrotArea.SurgeryPrefixData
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
# No logarithmic cluster penalty in the value of the complete-cycle exterior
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


@[expose] public def cap (c : ℂ) (n : ℕ) (C R T A : ℝ) :=
  C * Real.exp (Strip.mass c n R + 8*T*Strip.budget c n R C T A)

namespace Data
variable (u₀ : Data c n H C R T A)
include u₀

public theorem center :
    ‖Crowd.outside c n (complete n H) R (central H).val‖ ≤ cap c n C R T A := by
  have k := factor u₀.outside u₀.mem
  rw [Circuit.local_identity u₀.outside u₀.mem] at k
  have w := u₀.support.outer u₀.scale u₀.large u₀.margin
    (Nat.mod_le n (period H)) u₀.record_bound
  have f := mul_le_mul u₀.influence w (norm_nonneg _) (by positivity)
  have v := norm_pos_iff.mpr (Cluster.block_off u₀.outside
    (Finset.notMem_erase H (Circuit.near c n R)) (complete n H))
  apply le_of_mul_le_mul_left _ v
  rw [← k]
  refine f.trans_eq ?_
  rw [cap,Real.exp_add]
  ring

public lemma cap_large : 1 ≤ cap c n C R T A := by
  have p := u₀.positive
  have q := one_pos.trans_le u₀.one
  have e := u₀.mass_nonneg
  exact one_le_mul_of_one_le_of_one_le u₀.large (Real.one_le_exp (by positivity))

public lemma cost_bound :
    Real.log (Strip.price c n R (2*T) A * cap c n C R T A) ≤
      10*T*Strip.budget c n R C T A := by
  have p := Strip.price_pos c n R (2*T) A
  have q := one_pos.trans_le u₀.large
  have v := Strip.Local.log_price (c:=c) (n:=n) (R:=R) (A:=A) u₀.large T
  rw [cap,← mul_assoc,Real.log_mul (by positivity) (by positivity),Real.log_exp]
  linarith only [v,u₀.base,Real.log_nonneg u₀.large,
    le_mul_of_one_le_left (zero_le_one.trans u₀.one) u₀.scale]

public lemma lift (p : 0 ≤ t)
    (r : dist c (central H).val ≤ T*(R-dist c (central H).val))
    (h : B*dist c (central H).val = 40*T^2*Strip.budget c n R C T A*t) :
    2*Real.log (Strip.price c n R (2*T) A * cap c n C R T A)*t ≤
      B*((R-dist c (central H).val)/2) := by
  have w := u₀.positive
  have q := one_pos.trans_le u₀.one
  have a : 0 ≤ B := nonneg_of_mul_nonneg_left
    (h.ge.trans' (by positivity)) (center_dist_pos u₀.outside H)
  have f := mul_le_mul_of_nonneg_left r a
  apply le_of_mul_le_mul_left _ w
  linarith only [f,h,mul_le_mul_of_nonneg_right u₀.cost_bound (mul_nonneg w.le p)]

end Data

end Prefix

end
end MandelbrotArea.Periods.Surgery

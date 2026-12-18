module

public import MandelbrotArea.SurgeryStripBlock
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
# A lower bound for the derivative after removing just the local factors
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Strip

open Visits
open scoped Classical
open Crowd Circuit
open Expansion

variable {H G : ↑components} {D d α β T u h₀ : ℝ}


@[expose] public def price (c : ℂ) (n : ℕ) (R L A : ℝ) :=
  Real.exp (mass c n R + 10^25*L*A) * ((n:ℝ)+1)^3

public lemma price_pos (c : ℂ) (n : ℕ) (R L A : ℝ) :
    0 < price c n R L A := by unfold price; positivity

namespace Local
variable (u₀ : Local c n R A)
include u₀

public theorem minimum (a : 1 ≤ L) (j : i ≤ n)
    (v : R ≤ L*(R-r)) (h : x ∈ ball c r) :
    1 ≤ price c n R L A * ‖Crowd.outside c n i R x‖ := by
  let I := Circuit.near c n R
  have y := tendsto_nhdsWithin_of_tendsto_nhds (s:={x}ᶜ)
    ((outside_analytic c n i R x).continuousAt.norm.tendsto.const_mul (price c n R L A))
  apply ge_of_tendsto y
  filter_upwards [Cluster.block_near u₀.outside I i x,
    mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h)] with z q k
  have e : dist c z ≤ r := (dist_comm _ _).le.trans (mem_ball.mp k).le
  have f := u₀.raw a j (v.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left e R)
    (zero_le_one.trans a)))
  rw [Crowd.split u₀.outside j R,norm_mul] at f
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr q)
  unfold price I
  linarith only [f]

public lemma large_price (a : 1 ≤ L) (b : 1 ≤ C) :
    1 < price c n R L A * C := by
  have q := total_nonneg c n u₀.pos.le (Circuit.near c n R)
  have k := one_pos.trans_le u₀.large
  have p := one_pos.trans_le a
  rw [price,mass]
  exact one_lt_mul_of_lt_of_le
    (one_lt_mul_of_lt_of_le (Real.one_lt_exp_iff.mpr (by positivity))
      (one_le_pow₀ (by simp))) b

end Local

end Strip

end
end MandelbrotArea.Periods.Surgery

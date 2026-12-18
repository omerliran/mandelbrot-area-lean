module

public import MandelbrotArea.SurgeryPrefixComparison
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
# A linear derivative estimate weighted by all complete cycles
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


public lemma growth (p : (4:ℝ) ≤ k)
    (v : (10^11:ℝ)^k ≤ Real.exp B * 10^34) : (k:ℝ) ≤ B := by
  have q := Real.log_le_log (by positivity) v
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow,
    Real.log_pow,Real.log_pow] at q
  norm_num at q
  have a := log_lower (show 0 ≤ (9:ℝ) by norm_num)
  norm_num at a
  have b : 0 ≤ 11*(k:ℝ)-34 := by linarith only [p]
  linarith only [p,q,mul_le_mul_of_nonneg_left a b]

public theorem Data.estimate (u₀ : Data c n H C R T A) (v : Test c n H x)
    (k : 4 ≤ times n H) :
    times n H * (dist c (central H).val * jac H) ≤ 10^12 * cost c n C R T A := by
  have r : 10^11 ≤ offset H*jac H := by
    rw [offset]
    linarith only [(Edge.scales H).1]
  have y := growth k ((pow_le_pow_left₀ (by norm_num) r (n/period H)).trans (u₀.compare v))
  have b := (le_div_iff₀ (center_dist_pos u₀.outside H)).mp y
  have g : offset H*jac H ≤ 10^12 := by
    rw [offset]
    linarith only [(Edge.scales H).2]
  unfold times
  linarith only [mul_le_mul_of_nonneg_right b (jac_pos H).le,
    mul_le_mul_of_nonneg_left g u₀.cost_pos.le]

public lemma cost_le (s : c ∉ attracting) (h : Cluster.Nearest c n H)
    (b : 1 ≤ C) (a : 1 ≤ T) (v : R ≤ 2*dist c (central H).val)
    (p : dist c (central H).val ≤ R) :
    cost c n C R T (Strip.weight c n R) ≤ 10^28*T^3*
      (1+Real.log (((n:ℝ)+1)^3*C)+Strip.weight c n R) := by
  have r := (center_dist_pos s H).trans_le p
  have j := Real.log_nonneg (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by simp : (1:ℝ) ≤ n+1) (n:=3)) b)
  have k := (Strip.local_data s h p).large
  have g := Strip.mass_le s h r v
  have f : Strip.budget c n R C T (Strip.weight c n R) ≤
      10^26*T*(1+Real.log (((n:ℝ)+1)^3*C)+Strip.weight c n R) := by
    rw [Strip.budget]
    linarith only [a,j,k,g,le_mul_of_one_le_left j a,
      le_mul_of_one_le_left (zero_le_one.trans k) a]
  rw [cost]
  refine (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 64*T^2)).trans ?_
  have q := zero_le_one.trans a
  have y := zero_le_one.trans k
  linarith only [show 0 ≤ T^3*(1+Real.log (((n:ℝ)+1)^3*C)+Strip.weight c n R) by positivity]

end Prefix

end
end MandelbrotArea.Periods.Surgery

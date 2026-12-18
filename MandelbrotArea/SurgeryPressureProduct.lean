module

public import MandelbrotArea.SurgeryPressureTest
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
# Aggregating all radial gains with their actual multiplicities
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Pressure

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open Prefix (complete complete_le burden)
open RayProduct
open Parabola hiding offset

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}

open TwoScale (toll)


@[expose] public def strength (c : ℂ) (n : ℕ) (H : ↑components) (R t : ℝ) :=
  ∑ G ∈ (Circuit.near c n R).erase H, times (complete n H) G * (kernel c H G t/2)

namespace Test
variable (U₀ : Test c n H R T t x)
include U₀

public lemma single (h : period G ≤ n) :
    Real.exp (times (complete n H) G * (kernel c H G t/2)) *
      ‖Cluster.piece c (complete n H) G (central H).val‖ ≤
    Real.exp (times n G * (t/dist c (central H).val)) *
      ‖Cluster.piece c (complete n H) G x‖ := by
  have p := U₀.distance
  have r := U₀.positive
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (times_mono (complete_le n H) G) (by positivity :
      0 ≤ t / dist c (central H).val))) (norm_nonneg _))
  rw [Cluster.piece_norm,Cluster.piece_norm,times,Real.exp_nat_mul,Real.exp_nat_mul,
    ← mul_pow,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (U₀.gained G h) dist_nonneg

public theorem product :
    Real.exp (strength c n H R t) *
      ‖Cluster.block c (complete n H) ((Circuit.near c n R).erase H) (central H).val‖ ≤
    Real.exp (Strip.weight c n R * (t/dist c (central H).val)) *
      ‖Cluster.block c (complete n H) ((Circuit.near c n R).erase H) x‖ := by
  have p := U₀.distance
  have r := U₀.positive
  have k : (∑ G ∈ (Circuit.near c n R).erase H, times n G) ≤ Strip.weight c n R :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun G _ _ ↦ times_nonneg n G)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ t/dist c (central H).val)))
      (norm_nonneg _))
  rw [Cluster.block,Cluster.block,norm_prod,norm_prod,strength,Finset.sum_mul,Real.exp_sum,
    Real.exp_sum,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
    (fun G h ↦ U₀.single (Circuit.mem_near.mp (Finset.mem_of_mem_erase h)).1)

end Test

end Pressure

end
end MandelbrotArea.Periods.Surgery

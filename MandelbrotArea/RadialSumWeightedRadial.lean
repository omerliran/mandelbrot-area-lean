module

public import MandelbrotArea.RadialSumWeightedPrime
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Applying period weights directly to the scaled radial limits
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Weighted
open MandelbrotArea.Periods.RadialSum.Affine
open scoped Classical

variable {χ : ℕ → ℝ} {t v u α β : ℝ} {f₀ : ↑components → ℝ}
public theorem all_areas (h : Admissible χ) :
    HasSum (fun p ↦ χ p*area p) (3*π/8+amount χ) := by
  have H : HasSum (fun U : ↑components ↦ χ (period U) * volume.real U.val) (3*π/8+amount χ) := by
    refine ((hasSum_ite_eq first (3*π/8)).add (amount_sum h)).congr_fun fun U ↦ ?_
    by_cases u : U = first
    · subst U
      simp [first_period,h.one,first_area,row,rest]
    simp [rest,row,u]
  refine (H.tsum_fiberwise period).congr_fun fun p ↦ ?_
  rw [tsum_subtype (period ⁻¹' {p}) (fun U ↦ χ (period U)*volume.real U.val),tsum_eq_sum (s:=Collar.block p)]
  · rw [Collar.area_block,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U e
    rw [indicator_of_mem (show U ∈ period ⁻¹' {p} from Collar.mem_block.mp e),
      Collar.mem_block.mp e]
  exact fun U e ↦ indicator_of_notMem (show U ∉ period ⁻¹' {p} from mt Collar.mem_block.mpr e) _

public theorem weighted_atoms {W : ℂ → ℝ} (h : Admissible χ)
    (w : ∀ p : ℕ, ∀ z : ℂ, z^p = -1 → W z = χ p) :
    HasSum (fun z : {z : ℂ | ‖z‖ = 1} ↦ W z.val * atom z.val) (3*π/8+amount χ) := by
  let F := fun p z ↦ χ p * Periods.share p z
  have a : Summable (uncurry F) := by
    apply Summable.of_nonneg_of_le _ _ share_summable
    · exact fun x ↦ mul_nonneg (h.nonneg x.1) (share_nonneg x.1 x.2)
    exact fun x ↦ mul_le_of_le_one_left (share_nonneg _ _) (h.bound _)
  have b (z : ℂ) : ∑' q, F q z = W z * atom z := by
    rw [atom,← tsum_mul_left]
    apply tsum_congr
    intro q
    by_cases m : z^q = -1
    · rw [w q z m]
    simp [F,Periods.share,m]
  have g : Summable (fun z : ℂ ↦ W z * atom z) := by
    have G : Summable (fun z ↦ ∑' p, F p z) := a.prod_symm.prod
    exact G.congr b
  have U : support (fun z ↦ W z * atom z) ⊆ {z | ‖z‖ = 1} := by
    intro z i
    apply atom_support
    exact fun j ↦ i (by simp only [j, mul_zero])
  refine (g.subtype (fun z ↦ ‖z‖ = 1)).hasSum_iff.mpr ?_
  change (∑' z : {z : ℂ | ‖z‖ = 1}, W z.val * atom z.val) = _
  rw [tsum_subtype_eq_of_support_subset U,← (all_areas h).tsum_eq]
  calc
    _ = ∑' z, ∑' p, F p z := tsum_congr fun z ↦ (b z).symm
    _ = ∑' p, ∑' z, F p z := a.tsum_comm
    _ = _ := tsum_congr fun p ↦ by simp only [F,tsum_mul_left,Periods.share_total]

public theorem weighted_radial {W : ℂ → ℝ} (h : Admissible χ)
    (w : ∀ p : ℕ, ∀ z : ℂ, z^p = -1 → W z = χ p) :
    HasSum (fun z : {z : ℂ | ‖z‖ = 1} ↦ (W z.val : ℂ) * scaledRadial z.val)
      (-2 * ((3*π/8+amount χ : ℝ):ℂ)) := by
  refine ((Complex.hasSum_ofReal.mpr (weighted_atoms h w)).mul_left (-2)).congr_fun fun z ↦ ?_
  rw [scaledRadial_eq z.property,Complex.ofReal_mul]
  ring

end Weighted

end
end MandelbrotArea.Periods.RadialSum

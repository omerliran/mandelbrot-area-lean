module

public import MandelbrotArea.SurgeryRootFloorPointPasts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# A summable infinite past at a concentration point
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open Renorm.Envelope Renorm.Expansion Renorm.Julia
variable {η θ ε T S K : ℝ} {q h l : ℕ} {I : Finset ℕ}

public structure Past (c x : ℂ) (z : ℕ → ℂ) : Prop where
  base : z 0 = x
  moves : ∀ j, quad c (z (j+1)) = z j
  stays : ∀ j, z j ∈ orbitSet c
  finite : Summable (fun j ↦ ‖mulAt c (z j) j‖)

public lemma earlier (c : ℂ) (l : j < i) :
    quad c (recent c i (j+1)) = recent c i j := by
  unfold recent
  rw [show i-j=i-(j+1)+1 by omega]
  rfl

/-- Concentration implies the existence of an infinite backward
orbit with summable derivatives of the maps back to the endpoint. -/
public theorem heavy_past (s : InfiniteReturns c) (h : ¬Light c x) :
    ∃ z : ℕ → ℂ, Past c x z := by
  obtain ⟨B,p,F⟩ := heavy_pasts s h
  choose i L D G using fun m : ℕ ↦ F m (1/((m:ℝ)+1)) (by positivity)
  let S : Set (ℕ → ℂ) := {z | ∀ j, z j ∈ orbitSet c}
  have u : IsCompact S := isCompact_pi_infinite fun _ ↦ orbitSet_compact s
  obtain ⟨z,a,σ,b,t⟩ := u.tendsto_subseq (x:=fun m ↦ recent c (i m))
    (fun m j ↦ critical_in_orbit c _)
  have g (j : ℕ) : Tendsto (fun m ↦ recent c (i (σ m)) j) atTop (𝓝 (z j)) :=
    tendsto_pi_nhds.mp t j
  refine ⟨z,?_,?_,a,?_⟩
  · apply tendsto_nhds_unique (g 0)
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ (D (σ m)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp b.tendsto_atTop)
  · intro j
    refine tendsto_nhds_unique_of_eventuallyEq
      (((g (j+1)).pow 2).add tendsto_const_nhds) (g j) ?_
    filter_upwards [b.tendsto_atTop.eventually (eventually_gt_atTop j)] with m v
    exact earlier c (lt_of_lt_of_le v (L (σ m)))
  apply summable_of_sum_range_le (c:=B) (fun _ ↦ norm_nonneg _)
  intro n
  apply le_of_tendsto (tendsto_finsetSum (Finset.range n) (fun j _ ↦
    (((at_mul c j).tendsto _).comp (g j)).norm))
  filter_upwards [b.tendsto_atTop.eventually (eventually_ge_atTop n)] with m v
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.le_succ_of_le v)) (fun _ _ _ ↦ norm_nonneg _)) (G (σ m))

end
end MandelbrotArea.Periods.Surgery.RootFloor

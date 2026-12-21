module

public import MandelbrotArea.RadialSumAnnulusJulia
public import MandelbrotArea.RadialSumCutArcJets
public import MandelbrotArea.RadialSumQuadraticDisk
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
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.MeasureTheory.Constructions.HaarToSphere
/-!
# All components outside the disk of period two
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

namespace Reciprocal
open scoped ENNReal
variable {ι : Type} {Y : ι → ℂ → ℂ} {I : Finset ι} {S D : Set ℂ} {A C : ℝ}
open TracePair TracePair.Moving

variable {P : ℕ → Set ℂ} {W : ι → ℕ → Set ℂ}
variable {φ : ℂ → ℝ≥0∞} {G : ι → ℂ → ℂ}

namespace Moments
variable {l : ℕ} {w₀ : ℝ}

/-- The multiplier of the two-cycle, used also outside its attracting disk. -/
@[expose] public def scale (c : ℂ) : ℂ := 4*(c+1)

public theorem two_disk (h : ‖scale c‖ < 1) : c ∈ disk.val := by
  have e := (TracePair.Cut.ArcArea.continue_chart h.le
    (by intro z _; fun_prop) (Tip.two_at disk_period)).eq_of_nhds
  have t := inside disk (mem_ball_zero_iff.mpr h)
  rwa [e,show -1+scale c/4=c by unfold scale; ring] at t

@[expose] public def rest := attracting \ disk.val
public abbrev Other := {U : ↑components // U ≠ disk}

public lemma rest_subset : rest ⊆ MandelbrotArea.M :=
  fun _ h ↦ all_subset h.1

public lemma rest_finite : volume rest ≠ ⊤ :=
  measure_ne_top_of_subset rest_subset Interior.finite_M

public lemma parts (i : Other) : i.val.val ⊆ rest := by
  intro c h
  have a : c ∈ attracting := by rw [← components_cover]; exact mem_iUnion.mpr ⟨_,h⟩
  exact ⟨a,fun b ↦ disjoint_left.mp
    (components_disjoint i.val.property disk.property (fun e ↦ i.property (Subtype.ext e))) h b⟩

public theorem union : rest = ⋃ i : Other, i.val.val := by
  apply Subset.antisymm _ (iUnion_subset parts)
  rintro c ⟨a,b⟩
  rw [← components_cover] at a
  obtain ⟨U,h⟩ := mem_iUnion.mp a
  exact mem_iUnion.mpr ⟨⟨U,fun e ↦ b (e ▸ h)⟩,h⟩

public lemma open_rest : IsOpen rest := by
  rw [union]
  exact isOpen_iUnion (fun i ↦ component_open i.val.property)

public theorem annular (h : c ∈ rest) : 1 ≤ ‖scale c‖ ∧ ‖scale c‖ ≤ 12 := by
  refine ⟨le_of_not_gt (fun i ↦ h.2 (two_disk i)),?_⟩
  have e : ‖c‖ ≤ 2 := critical_bound (rest_subset h) 0
  rw [scale,norm_mul]
  have a := norm_add_le c 1
  rw [norm_one] at a
  norm_num
  linarith only [a,e]

@[expose] public def weight (c : ℂ) : ℝ := (‖scale c‖⁻¹)^2

public theorem weight_bounds (h : c ∈ rest) :
    1/144 ≤ weight c ∧ weight c ≤ 1 := by
  obtain ⟨a,b⟩ := annular h
  have e := inv_anti₀ (one_pos.trans_le a) b
  have t := inv_le_one_of_one_le₀ a
  unfold weight
  constructor
  · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) e 2)
  exact pow_le_one₀ (by positivity) t

end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum

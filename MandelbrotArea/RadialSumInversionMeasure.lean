module

public import MandelbrotArea.RadialSumInversionRows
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

import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Inverse moments of the exceptional set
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
namespace Inversion
open Passage
variable {E Y₀ : Set ℂ} {u v₁ : ℂ → ℂ} {J P₀ : ℝ}

/-- A function of k giving the inverse moments of a subset of M
outside the open period-two disk. -/
@[expose] public def data (E : Set ℂ) (k : ℕ) :=
  ∫ c in E, weight c^(k+2)

public structure Region (E : Set ℂ) : Prop where
  measurable : MeasurableSet E
  bounded : E ⊆ MandelbrotArea.M
  avoids : E ⊆ disk.valᶜ

public lemma residual : Region exceptional :=
  ⟨exceptional_measurable,sdiff_subset,exceptional_out⟩

public lemma others : Region rest :=
  ⟨open_rest.measurableSet,rest_subset,fun _ h ↦ h.2⟩

public lemma Region.finite (h : Region E) : volume E ≠ ⊤ :=
  measure_ne_top_of_subset h.bounded Interior.finite_M

public lemma Region.bounds (h : Region E) (p : c ∈ E) :
    1/144 ≤ weight c ∧ weight c ≤ 1 := by
  have m := (outside c).mp (h.avoids p)
  have l : ‖c‖ ≤ 2 := critical_bound (h.bounded p) 0
  have v := norm_add_le c (1:ℂ)
  rw [norm_one] at v
  have u : ‖scale c‖ ≤ 12 := by
    rw [scale,norm_mul,Complex.norm_ofNat]
    linarith only [l,v]
  exact ⟨le_trans (by norm_num)
    (pow_le_pow_left₀ (by norm_num) (inv_anti₀ (one_pos.trans_le m) u) 2),
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ m)⟩

public lemma Region.integrable (h : Region E) (k : ℕ) :
    IntegrableOn (fun c ↦ weight c^k) E := by
  have a : IntegrableOn (fun _ : ℂ ↦ (1:ℝ)) E := integrableOn_const h.finite
  refine Integrable.mono' a ((measurable_weight.pow_const k).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem h.measurable] with c e
  rw [Real.norm_eq_abs,abs_of_nonneg (power_nonneg _ _)]
  exact pow_le_one₀ (sq_nonneg _) (h.bounds e).2

public lemma power_portion (h : Region E) (k : ℕ) :
    (portion (testPower k) E).toReal = 16*data E k := by
  have e : portion (testPower k) E = ∫⁻ c in E, ENNReal.ofReal (16*weight c^(k+2)) := by
    apply setLIntegral_congr_fun h.measurable
    intro c p
    simp only [pull,derivative (h.avoids p),testPower,norm_mul,norm_neg,
      Complex.norm_ofNat,norm_pow,flip,norm_inv,weight]
    congr 1
    ring
  have a := (h.integrable (k+2)).const_mul 16
  rw [e,← ofReal_integral_eq_lintegral_ofReal a
    (Eventually.of_forall (fun c ↦ mul_nonneg (by norm_num) (power_nonneg (k+2) c))),
    ENNReal.toReal_ofReal (integral_nonneg fun c ↦
      mul_nonneg (by norm_num) (power_nonneg (k+2) c)),integral_const_mul]
  rfl
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum

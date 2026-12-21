module

public import MandelbrotArea.SurgeryYoungCoverage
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Splitting arbitrary discrete Hölder controls at their midpoint
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Young

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}
variable {F : ℂ → ℂ}
variable {η τ H K T μ α β ρ : ℝ}
variable {A₁ : ℕ → ℂ → ℂ} {J : ℕ → ℕ → ℝ}

open Punctures.Contacts

variable {U : ℕ → ℝ} {p : ℝ}

@[expose] public def pace (U : ℕ → ℝ) (α : ℝ) (i j : ℕ) := (U j-U i)^α

public lemma bisect (h : ∀ i j, i ≤ j → j ≤ n → U i ≤ U j)
    (d : i < j) (a : j ≤ n) :
    ∃ k, i ≤ k ∧ k < j ∧ U k-U i ≤ (1/2)*(U j-U i) ∧
      U j-U (k+1) ≤ (1/2)*(U j-U i) := by
  let r := (U i+U j)/2
  let S := (Finset.Ico i j).filter (fun k ↦ U k ≤ r)
  have b := h _ _ d.le a
  have w : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,d⟩,by
    unfold r;linarith only [b]⟩
  obtain ⟨k,t,y⟩ := S.exists_max_image id ⟨i,w⟩
  obtain ⟨v,l⟩ := Finset.mem_filter.mp t
  obtain ⟨v₁,v₂⟩ := Finset.mem_Ico.mp v
  refine ⟨k,v₁,v₂,by unfold r at l;linarith only [l],?_⟩
  have e : r ≤ U (k+1) := by
    by_cases f : k+1 < j
    · by_contra! g
      have u : k+1 ≤ k := y _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨Nat.le_succ_of_le v₁,f⟩,g.le⟩)
      omega
    rw [show k+1=j by omega]
    unfold r
    linarith only [b]
  unfold r at e
  linarith only [e]

public lemma pace_gauge (h : ∀ i j, i ≤ j → j ≤ n → U i ≤ U j) (d : 0 ≤ α) :
    Gauge (pace U α) n ((1/2)^α) := by
  refine ⟨fun i j y z ↦ Real.rpow_nonneg (sub_nonneg.mpr (h i j y z)) _,?_,?_⟩
  · intro i j k m a b e f
    exact Real.rpow_le_rpow (sub_nonneg.mpr (h _ _ b (e.trans f)))
      (sub_le_sub (h k m e f) (h i j a (b.trans (e.trans f)))) d
  intro i j a b
  obtain ⟨k,g,y,w,z⟩ := bisect h a b
  refine ⟨k,g,y,?_,?_⟩ <;>
    unfold pace <;>
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2)
      (sub_nonneg.mpr (h i j a.le b))]
  · exact Real.rpow_le_rpow (sub_nonneg.mpr (h i k g (y.le.trans b))) w d
  exact Real.rpow_le_rpow (sub_nonneg.mpr (h (k+1) j y b)) z d

public lemma pace_exponent (a : (1:ℝ)/2 < α) : 2*(((1:ℝ)/2)^α)^2 < 1 := by
  have h := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) (show (1:ℝ) < α*↑(2:ℕ) by push_cast;linarith)
  rw [Real.rpow_mul_natCast (by norm_num),Real.rpow_one] at h
  linarith only [h]
end Young

end
end MandelbrotArea.Periods.Surgery

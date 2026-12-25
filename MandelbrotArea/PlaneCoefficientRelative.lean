module

public import MandelbrotArea.PlaneCoefficientMeasure
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Ray.Analytic.Holomorphic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Piecewise
import Ray.Hartogs.Hartogs
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Integral.Average

/-!
# Uniform control of relative distortion
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Variation
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Gluing Rim DiskIndex Corridor Seam Bornology
open MandelbrotArea.Periods.Parapuzzle.Collar
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {φ ψ : ℂ → ℂ}
variable {D : Set (ℂ × ℂ)} {W Y : Set ℂ} {P : ℂ × ℂ → ℂ → ℂ} {J : ℂ → ℂ → ℂ} {p : ℂ × ℂ}
variable {L : ℂ → Set ℂ}
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  {u : Z} {A : Z → ℂ → ℂ}
variable {ρ : ℂ → ℂ} {B₀ : (ℂ × ℂ) × ℂ → ℂ}
variable {Δ : ℂ × ℂ → ℂ → ℂ}
variable {B₁ C₁ : Set ℂ}
variable {Φ Ψ : ℂ ≃ₜ ℂ} {t : ℂ × ℂ}
open MomentDbar Normalize
variable {A₀ : ℂ ≃ₜ ℂ}

variable {J₀ L₀ : ℂ × ℂ → ℂ → ℂ} {q : ℂ × ℂ}

variable {D₀ : ℂ →L[ℝ] ℂ} {β : ℂ → ℝ} {v : ℂ}

variable {H₁ H₂ Y₀ : ℂ ≃ₜ ℂ} {S₁ S₂ U₁ U₂ V₁ V₂ : Set ℂ}

open AccessPlane
open MandelbrotArea.Periods.Susceptibility.Phase.Blocks.TestResponse
variable {τ : ℂ} {L : ℂ → ℂ ≃ₜ ℂ} {D₁ : ℂ →L[ℝ] ℂ}

public lemma compact_bound (p : 0 ≤ r) (u : r < 1) (q : 0 ≤ R) (v : R < 1) :
    ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ a b : ℂ, ‖a‖ ≤ r → ‖b‖ ≤ R → ‖mobius a b‖ ≤ k := by
  let E := closedBall (0:ℂ) r ×ˢ closedBall (0:ℂ) R
  have c : IsCompact E := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have n : E.Nonempty := ⟨(0,0),mem_closedBall_self p,mem_closedBall_self q⟩
  have f (x : ℂ × ℂ) (i : x ∈ E) : ‖x.1‖ < 1 ∧ ‖x.2‖ < 1 :=
    ⟨(mem_closedBall_zero_iff.mp i.1).trans_lt u,(mem_closedBall_zero_iff.mp i.2).trans_lt v⟩
  have l : ContinuousOn (fun x : ℂ × ℂ ↦ mobius x.1 x.2) E :=
    (continuous_fst.sub continuous_snd).continuousOn.div
      (continuous_const.sub ((Complex.continuous_conj.comp continuous_fst).mul
        continuous_snd)).continuousOn (fun x i ↦ mobius_denom_ne_zero (f x i).1 (f x i).2)
  obtain ⟨x,i,j⟩ := c.exists_isMaxOn n l.norm
  exact ⟨_,norm_nonneg _,norm_mobius_lt_one (f x i).1 (f x i).2,
    fun a b w y ↦ j (show (a,b) ∈ E from
      ⟨mem_closedBall_zero_iff.mpr w,mem_closedBall_zero_iff.mpr y⟩)⟩

public lemma compose (D E : ℂ →L[ℝ] ℂ) :
    dz (D.comp E) = dz D * dz E + db D * conj (db E) ∧
    db (D.comp E) = dz D * db E + db D * conj (dz E) := by
  let a := dz D * dz E + db D * conj (db E)
  let b := dz D * db E + db D * conj (dz E)
  have m (x : ℂ) : D (E x) = a * x + b * conj x := by
    rw [split D,split E x]
    simp only [a,b,map_add,map_mul,starRingEnd_self_apply]
    ring
  change (_ - I * _)/2 = a ∧ (_ + I * _)/2 = b
  simp only [ContinuousLinearMap.comp_apply,m,map_one,Complex.conj_I]
  constructor
  · linear_combination -((a-b)/2)*Complex.I_mul_I
  · linear_combination ((a-b)/2)*Complex.I_mul_I

public lemma relation (a b c d u : ℂ) (j : a ≠ 0) (p : ‖u‖ < 1) (q : ‖b‖ < 1)
    (n : c*a + d*conj (b*a) ≠ 0)
    (e : c*(b*a) + d*conj a = u*(c*a + d*conj (b*a))) :
    c ≠ 0 ∧ ‖d/c‖ = ‖mobius b u‖ := by
  have k := mobius_denom_ne_zero q p
  have v : d * (conj a * (1 - conj b*u)) = c*a*(u-b) := by
    rw [map_mul] at e
    linear_combination e
  have y := mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr j) k
  have w : c ≠ 0 := by
    intro g
    rw [g,zero_mul,zero_mul] at v
    have z := (mul_eq_zero.mp v).resolve_right y
    simp [g,z] at n
  refine ⟨w,?_⟩
  have l := congrArg norm v
  simp only [norm_mul,Complex.norm_conj] at l
  rw [mobius,norm_div,norm_div,norm_sub_rev b,div_eq_div_iff
    (norm_pos_iff.mpr w).ne' (norm_pos_iff.mpr k).ne']
  apply mul_right_cancel₀ (norm_pos_iff.mpr j).ne'
  linear_combination l

end Variation
end
end MandelbrotArea.Periods.Parapuzzle

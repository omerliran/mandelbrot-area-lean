module

public import MandelbrotArea.PerturbSquareNormalize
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
/-!
# Replacing the moving target by the old source disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Folding
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Surgery.Perturb
open DiskIndex
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {φ ψ : ℂ → ℂ}

/-- Once we know the larger moving restriction is a genuine degree-two
disk cover, the old source itself works as a common target. -/
public lemma lock (u : DiskMap φ U) (o : IsOpen U) (k : IsCompact (closure U))
    (b : closure S ⊆ U) (i : closure U ⊆ T) (l : f 0 ∈ U)
    (c : closure (S ∩ f ⁻¹' T) ⊆ S) (h : QuadraticLike f (S ∩ f ⁻¹' T) T) :
    closure (S ∩ f ⁻¹' U) ⊆ S ∧ QuadraticLike f (S ∩ f ⁻¹' U) U := by
  have m : U ⊆ T := subset_closure.trans i
  have a : S ∩ f ⁻¹' T ⊆ U := inter_subset_left.trans (subset_closure.trans b)
  have v := Collar.retarget h u o k a i l
  rw [inter_assoc,← preimage_inter,inter_eq_self_of_subset_right m] at v
  exact ⟨(closure_mono (inter_subset_inter_right _ (preimage_mono m))).trans c,v⟩

/-- The inner disk already contains the base invariant set. -/
public lemma retained (u : DiskMap φ U) (v : DiskMap ψ V)
    (d : ∀ x ∈ disk, f (φ x) = ψ (x^2))
    (t : 0 < R) (b : R < 1) (j : U ⊆ ψ '' ball 0 (R^2)) :
    filled f U ⊆ φ '' ball 0 R := by
  intro x i
  obtain ⟨z,m,rfl⟩ := u.bij.surjOn (show x ∈ U from i 0)
  obtain ⟨y,h,e⟩ := j (show f (φ z) ∈ U from i 1)
  have l : R^2 < 1 := by nlinarith
  have k := v.bij.injOn (ball_subset_ball l.le h) (disk_square m) (e.trans (d z m))
  rw [k,mem_ball_zero_iff,norm_pow,sq_lt_sq₀ (norm_nonneg _) t.le] at h
  exact ⟨z,mem_ball_zero_iff.mpr h,rfl⟩

end Folding
end
end MandelbrotArea.Periods.Parapuzzle

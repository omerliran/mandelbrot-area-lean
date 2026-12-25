module

public import MandelbrotArea.CommonDiskLocal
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
# The two compact inclusions along a hybrid deformation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Corridor
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Gluing Rim DiskIndex
open MandelbrotArea.Periods.Parapuzzle.Collar
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {φ ψ : ℂ → ℂ}
variable {D : Set (ℂ × ℂ)} {W Y : Set ℂ} {P : ℂ × ℂ → ℂ → ℂ} {J : ℂ → ℂ → ℂ} {p : ℂ × ℂ}

/-- The axis has a distinguished invariant set and straightening value.
These are independent of the particular open buffer. -/
public structure Mark (P : ℂ × ℂ → ℂ → ℂ) (W X : Set ℂ) (w a : ℂ) : Prop where
  fixed : (0:ℂ) ∈ X
  exact_set : filled (P (a,0)) W = X
  value : ∀ (b : ℂ) (A : ℂ ≃ₜ ℂ), Principal (P (a,0)) W b A → b = w

public lemma Mark.restrict (d : Mark P W X w a) (i : X ⊆ U) (j : U ⊆ W) :
    Mark P U X w a := by
  have e := sandwich (f:=P (a,0)) j (d.exact_set.symm ▸ i)
  exact ⟨d.fixed,e.trans d.exact_set,fun b A l ↦ d.value _ _ (enlarge l j e)⟩

/-- Two compact inclusions survive together. The second uses joint
continuity of the inverses of the motion. -/
public lemma fit (d : Deformation f U w S r H) (q : QuadraticLike f U V)
    (o : IsOpen X) (k : IsOpen W) (l : IsCompact (closure W)) (t : a ∈ ball (0:ℂ) r)
    (i : H a '' filled f U ⊆ W) (j : closure W ⊆ H a '' X) :
    ∀ᶠ b in 𝓝 a, H b '' filled f U ⊆ W ∧ W ⊆ H b '' X := by
  have A : ∀ᶠ b in 𝓝 a, ∀ x ∈ filled f U, H b x ∈ W :=
    DiskIndex.tube q.compact fun x y ↦ (joint d.point d.start t x).eventually
      (k.eventually_mem (i ⟨_,y,rfl⟩))
  have B : ∀ᶠ b in 𝓝 a, ∀ x ∈ closure W, (H b).symm x ∈ X := by
    apply DiskIndex.tube l
    intro x v
    obtain ⟨y,p,rfl⟩ := j v
    apply (backward d.point d.start t _).eventually
    exact o.eventually_mem (by simpa using p)
  filter_upwards [A,B] with b s u
  exact ⟨image_subset_iff.mpr s,fun x h ↦ ⟨_,u _ (subset_closure h),
    (H b).apply_symm_apply x⟩⟩

end Corridor
end
end MandelbrotArea.Periods.Parapuzzle

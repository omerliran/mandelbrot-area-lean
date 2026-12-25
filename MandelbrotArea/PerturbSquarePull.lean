module

public import MandelbrotArea.PerturbSquareStability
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
# Pulling disk restrictions back to the dynamical plane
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

/-- Shrinking a disk in its intrinsic coordinate. -/
public lemma change_chart (j : DiskMap φ U) (b : DiskMap f S) (k : S ⊆ disk) :
    DiskMap (φ ∘ f) (φ '' S) :=
  DiskMap.of_bij (fun _ m ↦ (j.analytic _ (k (b.bij.mapsTo m))).comp
    (b.analytic _ m)) ((j.bij.injOn.mono k).bijOn_image.comp b.bij)

public lemma buffer (u : DiskMap φ U) (l : R < 1) :
    IsOpen (φ '' ball 0 R) ∧ IsCompact (closure (φ '' ball 0 R)) ∧
      closure (φ '' ball 0 R) ⊆ U := by
  have i : closedBall (0:ℂ) R ⊆ disk := closedBall_subset_ball l
  have c := u.analytic.continuousOn.mono i
  have h := closure_image c
  exact ⟨u.openImage _ isOpen_ball (ball_subset_ball l.le),
    ((isCompact_closedBall 0 R).image_of_continuousOn c).of_isClosed_subset isClosed_closure h,
    h.trans (image_subset_iff.mpr fun _ m ↦ u.bij.mapsTo (i m))⟩

/-- For a restriction cut out by a target disk, compact containment in
the buffer implies properness. -/
public lemma proper (k : IsCompact (closure S))
    (m : closure (S ∩ f ⁻¹' T) ⊆ S) (c : ContinuousOn f S) :
    IsCompact (closure (S ∩ f ⁻¹' T)) ∧
      ∀ K ⊆ T, IsCompact K → IsCompact ((S ∩ f ⁻¹' T) ∩ f ⁻¹' K) := by
  have d := k.of_isClosed_subset isClosed_closure (m.trans subset_closure)
  refine ⟨d,?_⟩
  intro K i j
  have e : (S ∩ f ⁻¹' T) ∩ f ⁻¹' K = closure (S ∩ f ⁻¹' T) ∩ f ⁻¹' K :=
    Subset.antisymm (inter_subset_inter subset_closure Subset.rfl) (fun _ h ↦ ⟨⟨m h.1,i h.2⟩,h.2⟩)
  rw [e]
  exact d.of_isClosed_subset ((c.mono m).preimage_isClosed_of_isClosed isClosed_closure
    j.isClosed) inter_subset_left

end Folding
end
end MandelbrotArea.Periods.Parapuzzle

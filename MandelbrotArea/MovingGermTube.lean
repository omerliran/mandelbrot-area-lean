module

public import MandelbrotArea.MovingGermJoint
public import MandelbrotArea.MovingGermGraph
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

/-!
# Joint holomorphy on the moving neighborhood of the little filled set
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace OrbitPatch
open Renorm Renorm.Recurrence Extremal Motion
open Renorm.Visits.Punctures
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {F G : ℂ → ℂ → ℂ} {Y : ℂ × ℂ → ℂ} {P : ℂ → ℂ}

/-- The moving open set in the product of the parameter and dynamical
planes. -/
@[expose] public def tube (H : ℂ → ℂ ≃ₜ ℂ) (r : ℝ) (S : Set ℂ) :=
  {p : ℂ × ℂ | p.1 ∈ ball (0:ℂ) r ∧ (H p.1).symm p.2 ∈ S}

public lemma open_tube (d : Deformation f U w S r H) : IsOpen (tube H r S) := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨a,x⟩ ⟨i,j⟩
  exact (continuousAt_fst.eventually (isOpen_ball.eventually_mem i)).and
    ((backward d.point d.start i x).eventually (d.domain.eventually_mem j))

@[expose] public def family (f : ℂ → ℂ) (H : ℂ → ℂ ≃ₜ ℂ) (a : ℂ) :=
  Extremal.move f (H a)

public lemma slices (d : Deformation f U w S r H) (q : QuadraticLike f U V)
    (e : (a,x) ∈ tube H r S) :
    ContinuousAt (uncurry (family f H)) (a,x) ∧ AnalyticAt ℂ (family f H a) x := by
  have h := backward d.point d.start e.1 x
  have b := (q.analytic _ (d.inside e.2)).continuousAt.comp
    (f:=fun p : ℂ × ℂ ↦ (H p.1).symm p.2) h
  exact ⟨(joint d.point d.start e.1 _).comp_of_eq (continuousAt_fst.prodMk b) rfl,
    d.analytic _ e.1 _ ⟨_,e.2,(H a).apply_symm_apply _⟩⟩

/-- Holomorphy at fixed dynamical coordinates, jointly in both variables
on the actual moving domain. -/
public theorem holomorphic (d : Deformation f U w S r H) (q : QuadraticLike f U V) :
    AnalyticOnNhd ℂ (uncurry (family f H)) (tube H r S) := by
  apply (differentiable_iff_analytic2 (open_tube d)).mp
  rintro ⟨a,x⟩ e
  apply DifferentiableAt.differentiableWithinAt
  let z := (H a).symm x
  apply along (f:=fun t ↦ H t z) _ (d.point _ a e.1).differentiableAt
    ((H a).apply_symm_apply x)
  · apply (d.point (f z) _ e.1).differentiableAt.congr_of_eventuallyEq
    exact Eventually.of_forall fun t ↦ by simp [family,Extremal.move]
  filter_upwards [(open_tube d).eventually_mem e] with p i
  exact slices d q i

end OrbitPatch
end
end MandelbrotArea.Periods.Parapuzzle

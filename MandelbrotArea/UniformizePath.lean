module

public import MandelbrotArea.UniformizeAxis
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

/-!
# An analytic deformation on a whole parameter disk with a common choice of inner return
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Extremal
open Renorm Renorm.Recurrence
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {ι : Type} {L : Filter ι} [NeBot L] {F G : ι → ℂ → ℂ}

open Gluing MomentDbar

@[expose] public def move (f : ℂ → ℂ) (H : ℂ ≃ₜ ℂ) (z : ℂ) :=
  H (f (H.symm z))

/-- A holomorphic motion of hybrid representatives along the center
line of the interpolation. The external replay supplies this structure. -/
public structure Deformation (f : ℂ → ℂ) (U : Set ℂ) (w : ℂ) (S : Set ℂ)
    (r : ℝ) (H : ℂ → ℂ ≃ₜ ℂ) : Prop where
  radius : 1 < r
  domain : IsOpen S
  encloses : filled f U ⊆ S
  inside : S ⊆ U
  start : ∀ z, H 0 z = z
  finish : Principal f U w (H 1)
  relation : ∀ z ∈ S, H 1 (f z) = quad w (H 1 z)
  point : ∀ z, AnalyticOnNhd ℂ (fun s ↦ H s z) (ball 0 r)
  fixed : ∀ s ∈ ball (0:ℂ) r, H s 0 = 0
  principal : ∀ s ∈ ball (0:ℂ) r, PrincipalOn (H s) (filled f U)
  analytic : ∀ s ∈ ball (0:ℂ) r, AnalyticOnNhd ℂ (move f (H s)) (H s '' S)

variable {H : ℂ → ℂ ≃ₜ ℂ}

public lemma Deformation.endpoints (d : Deformation f U w S r H) :
    move f (H 0) = f ∧ EqOn (move f (H 1)) (quad w) (H 1 '' S) := by
  constructor
  · funext z
    have i : (H 0).symm z = z := (H 0).injective (by rw [Homeomorph.apply_symm_apply,d.start z])
    rw [move,i,d.start]
  rintro _ ⟨z,k,rfl⟩
  rw [move,Homeomorph.symm_apply_apply,d.relation _ k]

public theorem Deformation.restrict (d : Deformation f U w S r H)
    (q : QuadraticLike f U V) (h : (0:ℂ) ∈ filled f U) :
    ∃ X Y : Set ℂ, QuadraticLike f X Y ∧ closure Y ⊆ S ∧
      filled f X = filled f U ∧
      ∀ s ∈ ball (0:ℂ) r,
        QuadraticLike (move f (H s)) (H s '' X) (H s '' Y) ∧
        H s '' filled f U = filled (move f (H s)) (H s '' X) ∧
        (0:ℂ) ∈ filled (move f (H s)) (H s '' X) ∧
        ∀ (b : ℂ) (G : ℂ ≃ₜ ℂ), Principal (move f (H s)) (H s '' X) b G → b = w := by
  obtain ⟨X,Y,l,k,j,u⟩ := axis q d.finish h d.domain d.encloses
  refine ⟨X,Y,l,k.trans inter_subset_right,j,?_⟩
  intro s i
  exact u _ _ (d.fixed _ i) (d.principal _ i) (d.analytic _ i)
    (fun z _ ↦ by rw [move,Homeomorph.symm_apply_apply])

end Extremal
end
end MandelbrotArea.Periods.Parapuzzle

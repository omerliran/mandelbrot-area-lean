module

public import MandelbrotArea.UniformizeTransport
public import MandelbrotArea.CollarGermInner
public import MandelbrotArea.CollarGermQuadratic
public import MandelbrotArea.CollarGermReturn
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
# One exact inner return and a constant label for every transported source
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

open Rim Gluing MomentDbar

/-- Choose one inner return for an entire collection of conjugacies
defined on the same neighborhood. Any principal charts chosen later on
the transported source have the original connected label. -/
public theorem axis {P : ℂ ≃ₜ ℂ} (q : QuadraticLike f U V)
    (d : Principal f U w P) (h : (0:ℂ) ∈ filled f U)
    (o : IsOpen S) (i : filled f U ⊆ S) :
    ∃ X Y : Set ℂ, QuadraticLike f X Y ∧ closure Y ⊆ U ∩ S ∧
      filled f X = filled f U ∧
      ∀ (H : ℂ ≃ₜ ℂ) (g : ℂ → ℂ), H 0 = 0 →
        PrincipalOn H (filled f U) → AnalyticOnNhd ℂ g (H '' S) →
        (∀ z ∈ S, g (H z) = H (f z)) →
        QuadraticLike g (H '' X) (H '' Y) ∧
        H '' filled f U = filled g (H '' X) ∧
        (0:ℂ) ∈ filled g (H '' X) ∧
        ∀ (b : ℂ) (G : ℂ ≃ₜ ℂ), Principal g (H '' X) b G → b = w := by
  obtain ⟨X,Y,l,j,k,_⟩ := Collar.inner q h o i
  refine ⟨X,Y,l,k,j,?_⟩
  intro H g e v a t
  have r : X ⊆ S := subset_closure.trans (l.inside.trans
    (subset_closure.trans (k.trans inter_subset_right)))
  have m (z) (u : z ∈ X) := t _ (r u)
  have p : H '' filled f U = filled g (H '' X) := by rw [← j,carries m]
  have b : (0:ℂ) ∈ filled g (H '' X) := by rw [← p];exact ⟨_,h,e⟩
  refine ⟨transport l e (a.mono (image_mono r)) m,p,b,?_⟩
  intro y G j'
  have c := d.critical.mpr h
  have c' := j'.critical.mpr b
  have u : Bridge.Change H (filled f U) :=
    Bridge.direct v.1 v.displacement v.conformal
  exact (Bridge.compare_charts c c' (d.chart c) (j'.chart c') u p o i
    (fun _ m' ↦ (t _ m').symm)).symm

end Extremal
end
end MandelbrotArea.Periods.Parapuzzle

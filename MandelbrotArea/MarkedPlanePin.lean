module

public import MandelbrotArea.MarkedPlaneEntire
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
/-!
# No additive normalization term survives at the critical point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Normalize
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

/-- The two sheets are exchanged by negation in the original chart.
Their images under the normalized conjugacy must be negatives, so
the conjugacy preserves zero. -/
public lemma pin (q : QuadraticLike f U V)
    (h : ∀ᶠ z in 𝓝 (0:ℂ), Φ (f z) = quad c (Φ z)) : Φ 0 = 0 := by
  obtain ⟨φ,ψ,u,_,e,d⟩ := q.degree_two
  have a : Tendsto φ (𝓝 (0:ℂ)) (𝓝 0) := by
    simpa only [e] using (u.analytic _ Charts.center_mem).continuousAt.tendsto
  have b : Tendsto (fun z : ℂ ↦ -z) (𝓝 (0:ℂ)) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℂ))
  have v := ((Φ.continuous.tendsto 0).comp a)
  have j : (fun z ↦ Φ (φ (-z))) =ᶠ[𝓝[≠] (0:ℂ)] fun z ↦ -Φ (φ z) := by
    apply eventually_nhdsWithin_iff.mpr
    have i : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ disk := isOpen_ball.eventually_mem Charts.center_mem
    filter_upwards [a.eventually h,(a.comp b).eventually h,i,b.eventually i] with z k l m n
    intro t
    have w : quad c (Φ (φ (-z))) = quad c (Φ (φ z)) := by
      simp only [comp_apply] at l
      rw [← l,← k,d _ n,d _ m,neg_sq]
    have y := sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel
      (show (Φ (φ (-z)))^2 + c = (Φ (φ z))^2 + c from w))
    exact y.resolve_left (fun r ↦ t (neg_eq_self.mp (u.bij.injOn n m (Φ.injective r))))
  exact neg_eq_self.mp (tendsto_nhds_unique_of_eventuallyEq
    ((v.comp b).mono_left nhdsWithin_le_nhds)
    (v.neg.mono_left nhdsWithin_le_nhds) j).symm

public theorem centered (q : QuadraticLike f U V) (d : Differentiable ℂ g)
    (h : Tendsto (fun z ↦ Φ z - z) (cocompact ℂ) (𝓝 0))
    (e : ∀ᶠ z in cocompact ℂ, g (Φ z) = Φ (quad c z))
    (i : ∀ᶠ z in 𝓝 (0:ℂ), Φ (f z) = g (Φ z)) :
    Φ 0 = 0 ∧ g = quad (Φ (f 0)) := by
  have b := entire d h e
  have a := pin (c:=g 0) (Φ:=Φ) q (by rw [← b];exact i)
  have v := i.self_of_nhds
  rw [a] at v
  exact ⟨a,by rw [v];exact b⟩

end Normalize
end
end MandelbrotArea.Periods.Parapuzzle

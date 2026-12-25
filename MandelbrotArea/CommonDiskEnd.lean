module

public import MandelbrotArea.CommonDiskChain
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
# Identification of the two endpoint parameters by germ comparison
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
variable {L : ℂ → Set ℂ}

open Outside Renorm.Julia

/-- Instantiate both end germs of the overlap argument in the original
dynamical plane, with no change of the input parameters. -/
public theorem covered (d : Regularity)
    (o : IsOpen U) (v : IsOpen V) (k : IsCompact (closure U)) (j : closure U ⊆ V)
    (l : closure (source (n+1) U V c) ⊆ U)
    (q : QuadraticLike ((quad c)^[n+1]) (source (n+1) U V c) V)
    (h : (0:ℂ) ∈ little (n+1) U V c)
    (b : ∀ᶠ t in 𝓝 c, ∃ A : ℂ ≃ₜ ℂ,
      Principal ((quad t)^[n+1]) (source (n+1) U V t) (f t) A)
    (m : ∀ᶠ t in 𝓝 c, t ∈ X ↔ (0:ℂ) ∈ little (n+1) U V t)
    (z : Deformation ((quad c)^[n+1]) (source (n+1) U V c) (f c) S r H) :
    Overlap.Covered f X M c := by
  obtain ⟨J,t,u⟩ := (track z q h).chain (convex_ball _ _).isPreconnected d
  have i : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self (zero_lt_one.trans z.radius)
  have g : (1:ℂ) ∈ ball (0:ℂ) r := mem_ball_zero_iff.mpr
    (by rw [norm_one];exact z.radius)
  have a := z.finish.critical.mpr h
  refine ⟨J,_,t,i,g,?_,?_⟩
  · obtain ⟨W,o₀,b₀,e₀,m₀⟩ := u _ i
    have y : H 0 '' little (n+1) U V c = little (n+1) U V c := by
      rw [show ⇑(H 0) = id from funext z.start,image_id]
    apply Collar.first o v k j l b m b₀ o₀ (e₀.trans y) _ m₀
    exact fun _ _ ↦ Eventually.of_forall fun p ↦ by rw [initial z]
  obtain ⟨W,o₁,b₁,e₁,m₁⟩ := u _ g
  have y := z.finish.image.trans (boundedSet_eq a)
  have f₀ : body (f c) ⊆ H 1 '' S := by rw [← y];exact image_mono z.encloses
  apply Collar.last a b₁ o₁ (e₁.trans y) _ m₁
  intro x s
  filter_upwards [continuousAt_snd.eventually
    (((H 1).isOpenMap _ z.domain).eventually_mem (f₀ s))] with p v
  exact terminal z p.1 v

end Corridor
end
end MandelbrotArea.Periods.Parapuzzle

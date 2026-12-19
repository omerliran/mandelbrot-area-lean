module

public import MandelbrotArea.RimReturnPlanePunctureDense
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

/-!
# Moving a continuous representative through an unramified point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
namespace Punctured
variable {D₀ E₁ E₂ : Set ℂ} {y₀ : ℂ} {N₀ : ℕ}
namespace Branch
open scoped ComplexConjugate
variable {σ₀ : Type} [Fintype σ₀] {D₁ : σ₀ → ℂ → ℂ} {y₁ : Fin 6 → ℂ}
/-- A continuous representative modulo a countable set near one point. -/
@[expose] public def regularAt (H : ℂ → ℂ) (x : ℂ) :=
  ∃ g : ℂ → ℂ, ContinuousAt g x ∧
    ∃ S : Set ℂ, S.Countable ∧ ∀ᶠ z in 𝓝 x, z ∉ S → H z = g z

public lemma forward (L : Law f H univ O a) (m : regularAt H x)
    (d : deriv f x ≠ 0) : regularAt H (f x) := by
  obtain ⟨g,q,S,s,k⟩ := m
  have j := L.sheetMap.hol x (mem_univ _)
  obtain ⟨G,A,V,W⟩ : ∃ G : ℂ → ℂ, AnalyticAt ℂ G (f x) ∧ G (f x) = x ∧
      ∀ᶠ z in 𝓝 (f x), f (G z) = z :=
    ⟨_,j.analyticAt_localInverse d,(j.hasStrictDerivAt.eventually_left_inverse d).self_of_nhds,
      j.hasStrictDerivAt.eventually_right_inverse d⟩
  let F (y : ℂ) := a*g y/(deriv f y)^2
  have B : ContinuousAt F x := (q.const_mul _).div (j.deriv.continuousAt.pow 2)
    (pow_ne_zero _ d)
  refine ⟨F ∘ G,B.comp_of_eq A.continuousAt V,_,(s.union
    (cut_count L.sheetMap L.form)).image f,?_⟩
  have U : Tendsto G (𝓝 (f x)) (𝓝 x) := by simpa only [V] using A.continuousAt.tendsto
  filter_upwards [U.eventually k,U.eventually (j.deriv.continuousAt.eventually_ne d),W]
    with y t p e u
  have M : G y ∉ S ∪ cut f univ O := fun h ↦ u ⟨G y,h,e⟩
  obtain ⟨i,b⟩ := (off_cut (mem_univ (G y))).mp (fun h ↦ M (Or.inr h))
  have h := L.balance _ (mem_univ _) i b
  rw [t (fun r ↦ M (Or.inl r)),e] at h
  exact (eq_div_iff (pow_ne_zero 2 p)).mpr ((mul_comm _ _).trans h)

public lemma along (L : Law f H univ O a) (m : x ∈ O) (n : ℕ)
    (d : deriv (f^[n]) x ≠ 0) : regularAt H (f^[n] x) := by
  induction n with
  | zero =>
    exact ⟨H,(L.form.hol x m).continuousAt,∅,countable_empty,
      Eventually.of_forall fun _ _ ↦ rfl⟩
  | succ n ih =>
    have D := L.sheetMap.hol
    rw [iterate_succ',deriv_comp _ (D _ (mem_univ _)).differentiableAt
      (iterates D n _ (mem_univ _)).differentiableAt] at d
    rw [iterate_succ_apply']
    exact forward L (ih (right_ne_zero_of_mul d)) (left_ne_zero_of_mul d)

public theorem singular (i : y ∈ criticalValues H O) : ¬regularAt H y := by
  obtain ⟨f,a,b,L,v,d,u,e,rfl⟩ := i
  rintro ⟨G,C,S,s,t⟩
  have z := L.pull C (Or.inl d) s t
  have y := L.through (x:=b) (by rwa [e])
  apply explosion L.sheetMap.hol v d u e
  apply L.form.small_bad.mono
  intro w t p
  apply t
  refine ⟨0,b,fun k ↦ u (k.symm ▸ e),0,?_⟩
  filter_upwards [L.form.open_good.mem_nhds p] with x l n _
  exact ⟨L.avoid z l n,L.avoid y l n⟩

public lemma forced_critical (L : Law f H univ O a) (m : x ∈ O) (n : ℕ)
    (d : f^[n] x ∈ criticalValues H O) : deriv (f^[n]) x = 0 := by
  by_contra j
  exact singular d (along L m n j)

end Branch

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

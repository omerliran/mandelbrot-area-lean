module

public import MandelbrotArea.RimReturnPlanePunctureOmission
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
# A countable exceptional set for two omitted values must be finite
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
public lemma finite_orbit (u : n < m) (k : f^[n] x = f^[m] x) :
    (range fun i : ℕ ↦ f^[i] x).Finite := by
  have t (i : ℕ) : ∃ j < m, f^[j] x = f^[i] x := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases d : i < m
      · exact ⟨i,d,rfl⟩
      obtain ⟨j,g,v⟩ := ih (i-m+n) (by omega)
      refine ⟨j,g,v.trans ?_⟩
      rw [iterate_add_apply,k,← iterate_add_apply,Nat.sub_add_cancel (le_of_not_gt d)]
  apply ((finite_Iio m).image (fun i ↦ f^[i] x)).subset
  rintro _ ⟨i,rfl⟩
  exact t i

public theorem exceptional_finite (o : IsOpenMap f) (h : ((omission f)ᶜ).Countable) :
    ((omission f)ᶜ).Finite := by
  by_contra u
  have e : ((omission f)ᶜ).Infinite := u
  obtain ⟨x,m,r,d,T⟩ := scattered h omission_open.isClosed_compl Subset.rfl e.nonempty
  have t : ∀ᶠ y in 𝓝 x, y ∉ omission f → y = x :=
    (eventually_mem_set.mpr (ball_mem_nhds x d)).mono fun z g v ↦ T _ v (mem_ball.mp g).le
  obtain ⟨a,p,b,q,l⟩ := e.nontrivial
  have A := forced o m t p q l
  obtain ⟨i,_,I⟩ := A 0
  obtain ⟨j,J,K⟩ := A (i+1)
  obtain ⟨n,N,U⟩ := A (j+1)
  have g : (range fun k : ℕ ↦ f^[k] x).Finite := by
    by_cases y : f^[i] x = f^[j] x
    · exact finite_orbit J y
    by_cases z : f^[i] x = f^[n] x
    · exact finite_orbit (by omega) z
    exact finite_orbit N (by rcases I with I|I <;> rcases K with K|K <;>
      rcases U with U|U <;> grind)
  obtain ⟨a,P,b,Q,D⟩ := (e.sdiff g).nontrivial
  obtain ⟨i,_,G|G⟩ := forced o m t P.1 Q.1 D 0
  · exact P.2 ⟨i,G⟩
  · exact Q.2 ⟨i,G⟩

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

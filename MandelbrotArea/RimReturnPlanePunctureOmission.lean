module

public import MandelbrotArea.RimReturnPlanePunctureDomain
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
# Points where every late tail misses at most one value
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
/-- Local omission of two fixed values from some iterate onward. -/
@[expose] public def omission (f : ℂ → ℂ) : Set ℂ :=
  {x | ∃ a b : ℂ, a ≠ b ∧ ∃ N : ℕ, ∀ᶠ z in 𝓝 x, ∀ n ≥ N,
    f^[n] z ≠ a ∧ f^[n] z ≠ b}

public lemma omission_open : IsOpen (omission f) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨a,b,d,N,t⟩
  filter_upwards [eventually_eventually_nhds.mpr t] with y v
  exact ⟨a,b,d,N,v⟩

public lemma omission_forward (o : IsOpenMap f) (m : x ∈ omission f) :
    f x ∈ omission f := by
  obtain ⟨a,b,d,N,q⟩ := m
  refine ⟨a,b,d,N,?_⟩
  filter_upwards [o.image_mem_nhds q] with y w n u
  obtain ⟨z,g,rfl⟩ := w
  exact g (n+1) (by omega)

public lemma omission_iterate (o : IsOpenMap f) (m : x ∈ omission f) (n : ℕ) :
    f^[n] x ∈ omission f := by
  induction n with
  | zero => exact m
  | succ n ih =>
    rw [iterate_succ_apply']
    exact omission_forward o ih

public theorem omission_subset (k : IsClosed E) (m : a ∈ E) (n : b ∈ E) (d : a ≠ b)
    (h : ∀ x, f x ∈ E → x ∈ E) : (omission f)ᶜ ⊆ E := by
  intro x e
  by_contra v
  apply e
  refine ⟨a,b,d,0,?_⟩
  filter_upwards [k.isOpen_compl.mem_nhds v] with z w j _
  have t : f^[j] z ∉ E := by
    induction j with
    | zero => exact w
    | succ j u =>
      rw [iterate_succ_apply']
      exact fun r ↦ u (by omega) (h _ r)
  exact ⟨fun r ↦ t (r.symm ▸ m),fun r ↦ t (r.symm ▸ n)⟩

public lemma forced (o : IsOpenMap f) (m : x ∉ omission f)
    (t : ∀ᶠ y in 𝓝 x, y ∉ omission f → y = x)
    (p : a ∉ omission f) (q : b ∉ omission f) (d : a ≠ b) (N : ℕ) :
    ∃ n ≥ N, f^[n] x = a ∨ f^[n] x = b := by
  by_contra! h
  apply m
  refine ⟨a,b,d,N,?_⟩
  filter_upwards [t] with z l n g
  by_cases e : z ∈ omission f
  · have v := omission_iterate o e n
    exact ⟨fun j ↦ p (j ▸ v),fun j ↦ q (j ▸ v)⟩
  rw [l e]
  exact h _ g

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

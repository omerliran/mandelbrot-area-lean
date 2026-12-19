module

public import MandelbrotArea.RimReturnPlanePostRank
public import MandelbrotArea.RimReturnPlaneDense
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
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Isolated values in a countable closed set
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
public lemma scattered (e : E.Countable) (k : IsClosed E) (m : S ⊆ E)
    (w : S.Nonempty) :
    ∃ y ∈ S, ∃ r : ℝ, 0 < r ∧ ∀ z ∈ S, dist z y ≤ r → z = y := by
  by_contra! n
  have P : Preperfect S := by
    apply preperfect_iff_nhds.mpr
    intro x h D b
    obtain ⟨r,p,g⟩ := Metric.nhds_basis_closedBall.mem_iff.mp b
    obtain ⟨y,q,z,t⟩ := n x h r p
    exact ⟨y,⟨g (mem_closedBall.mpr z),q⟩,t⟩
  obtain ⟨F,R,_,D⟩ := P.perfect_closure.exists_nat_bool_injection w.closure
  have j := e.mono (R.trans (closure_minimal m k))
  let G (x : ℕ → Bool) : range F := ⟨F x,mem_range_self _⟩
  have i : Injective G := fun _ _ h ↦ D (congrArg Subtype.val h)
  have := Set.countable_coe_iff.mpr j
  obtain ⟨f,h⟩ := i.countable.exists_injective_nat
  let Z (S : Set ℕ) (n : ℕ) := decide (n ∈ S)
  apply Function.cantor_injective (f ∘ Z)
  intro A B m
  have z : Z A = Z B := h m
  exact Set.ext fun n ↦ by simpa [Z] using congrFun z n

public lemma whole (e : Eᶜ.Countable) : IsPreconnected E := by
  simpa using (e.isConnected_compl_of_one_lt_rank (by simp)).2

public lemma full (e : Eᶜ.Countable) : Dense E := by
  simpa using e.dense_compl ℂ

public lemma thick (o : IsOpen U) (k : S.Countable) (m : x ∈ U) :
    ∃ᶠ z in 𝓝 x, z ∈ U \ S := by
  have v := mem_closure_iff_frequently.mp (k.dense_compl ℂ x)
  exact (v.and_eventually (o.eventually_mem m)).mono fun _ b ↦ ⟨b.2,b.1⟩

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

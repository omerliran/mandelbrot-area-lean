module

public import MandelbrotArea.RimReturnPlanePuncturePrefix
public import MandelbrotArea.RimReturnPlaneFinite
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
# A varying domain away from earlier critical values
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
variable {R₀ : ι → ℝ} {Λ : ℝ → ℝ}

@[expose] public def window (c : ℂ) (k n : ℕ) (t : ℝ) :=
  {x : ℂ | ‖x‖ ≤ t ∧ separated c k n x (1/t)}

@[expose] public def growth (c : ℂ) (k n : ℕ) (H : ℂ → ℂ) (Λ : ℝ → ℝ) (R M : ℝ) :=
  ∀ t : ℝ, 1 ≤ t → t ≤ R → ∀ z ∈ window c k n t, ‖H z‖ ≤ Λ t*M

public lemma larger (p : 0 < t) (w : t ≤ R) :
    window c k n t ⊆ window c k n R := by
  intro z u
  have m := one_div_le_one_div_of_le p w
  exact ⟨u.1.trans w,m.trans u.2.1,fun j e ↦ m.trans (u.2.2 _ e)⟩

public lemma eventually_inside (u : x ∈ domain l c κ₀ ν₀) :
    ∃ t r : ℝ, 1 ≤ t ∧ 0 < r ∧ ∀ᶠ i in l, ball x r ⊆ window c (κ₀ i) (ν₀ i) t := by
  obtain ⟨r,p,h⟩ := u
  let t := max 1 (max (‖x‖+r) (1/(r/2)))
  have k : 1 ≤ t := le_max_left _ _
  have a : ‖x‖+r ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have b : 1/(r/2) ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  have j : 1/t ≤ r/2 := (one_div_le (one_pos.trans_le k) (half_pos p)).mpr b
  refine ⟨t,r/2,k,half_pos p,?_⟩
  filter_upwards [h] with i v z m
  have l := mem_ball.mp m
  refine ⟨?_,v.shrink (by linarith only [j,l])⟩
  rw [dist_eq_norm] at l
  linarith only [a,l,p,norm_sub_norm_le z x]

public lemma window_limit (e : 0 < M) (h : Tendsto V₁ l (𝓝 x))
    (w : ∀ i, V₁ i ∈ window c (κ₀ i) (ν₀ i) M) : x ∈ domain l c κ₀ ν₀ := by
  have k : 0 < 1/M := by positivity
  refine ⟨_,half_pos k,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp h _ (half_pos k)] with i d
  exact (w i).2.shrink (by rw [dist_comm]; linarith only [d])

public lemma regular_on (g : ∀ i, growth c (κ₀ i) (ν₀ i) (Y i) Λ (R₀ i) 1)
    (t : Tendsto R₀ l atTop) : domain l c κ₀ ν₀ ⊆ regularSet l Y := by
  intro x m
  obtain ⟨r,d,p,q,A⟩ := eventually_inside m
  refine ⟨ball x d,ball_mem_nhds _ q,Λ r*1,?_⟩
  filter_upwards [A,t.eventually (eventually_ge_atTop r)] with i v u z e
  exact g _ _ p u z (v e)

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

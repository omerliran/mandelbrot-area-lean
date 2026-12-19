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
# The first entry automatically avoids every earlier pole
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
@[expose] public def separated (c : ℂ) (k n : ℕ) (x : ℂ) (ε : ℝ) :=
  ε ≤ ‖x‖ ∧ ∀ j < n, ε ≤ dist (critical j c / critical k c) x

@[expose] public def domain (l : Filter ι) (c : ℂ) (κ₀ ν₀ : ι → ℕ) : Set ℂ :=
  {x | ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in l, separated c (κ₀ i) (ν₀ i) x ε}

public lemma separated.shrink (h : separated c k n x r) (t : dist y x+s ≤ r) :
    separated c k n y s := by
  refine ⟨?_,?_⟩
  · rw [dist_comm,dist_eq_norm] at t
    linarith only [h.1,t,norm_sub_norm_le x y]
  intro j d
  linarith only [h.2 _ d,t,dist_comm y x,dist_triangle (critical j c/critical k c) y x]

public lemma domain_open : IsOpen (domain l c κ₀ ν₀) := by
  rw [Metric.isOpen_iff]
  rintro x ⟨r,t,q⟩
  refine ⟨r/2,half_pos t,?_⟩
  intro y f
  exact ⟨r/2,half_pos t,q.mono fun i w ↦ w.shrink (by linarith only [mem_ball.mp f])⟩

public lemma domain_mem (h : ∀ i, ν₀ i ≤ κ₀ i) (j : z ∈ clear l c κ₀)
    (d : z ≠ 0) : z ∈ domain l c κ₀ ν₀ := by
  obtain ⟨r,t,q⟩ := j
  refine ⟨_,lt_min t (norm_pos_iff.mpr d),?_⟩
  filter_upwards [q] with i a
  exact ⟨min_le_right _ _,fun j m ↦ (min_le_left _ _).trans (a _ (m.le.trans (h i)))⟩

public lemma domain_count (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (h : ∀ i, Shielded c (κ₀ i) B) (v : ∀ i, ν₀ i ≤ κ₀ i) :
    ((domain (L:Filter ι) c κ₀ ν₀)ᶜ).Countable := by
  apply ((post_countable L s b h).insert 0).mono
  intro z m
  by_cases k : z = 0
  · exact Or.inl k
  exact Or.inr fun g ↦ m (domain_mem v g k)

public lemma marked [l.NeBot] (s : InfiniteReturns c)
    (h : ∀ i, Shielded c (κ₀ i) B)
    (q : Passage c κ₀ ν₀ P₀ V₁ Y G p v l K) :
    v*p ∈ domain l c κ₀ ν₀ := by
  have e := norm_pos_iff.mp (one_pos.trans_le q.scale)
  have P : p ≠ 0 := by
    intro d
    have z := shield_size s h q
    have C : G 0 = 0 := d ▸ q.zero
    exact (zero_lt_one : (0:ℝ) < 1).not_ge (by simpa [C] using z)
  have a := norm_pos_iff.mpr (mul_ne_zero e P)
  have d : ‖v*p‖ < ‖v‖ := by
    rw [norm_mul]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr e) q.inside
  obtain ⟨R,u,t⟩ := exists_between d
  refine ⟨_,lt_min a (sub_pos.mpr u),?_⟩
  filter_upwards [q.factor.norm.eventually (lt_mem_nhds t)] with i j
  refine ⟨min_le_left _ _,?_⟩
  intro n m
  have w : ‖V₁ i‖ ≤ ‖critical n c/critical (κ₀ i) c‖ := by
    rw [norm_div,le_div_iff₀ (norm_pos_iff.mpr (s.no_center _)),mul_comm]
    exact (q.marker i).first _ m
  rw [dist_eq_norm]
  exact (min_le_right _ _).trans
    ((sub_le_sub_right (j.le.trans w) _).trans (norm_sub_norm_le _ _))

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

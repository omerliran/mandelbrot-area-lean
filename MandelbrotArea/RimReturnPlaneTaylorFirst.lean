module

public import MandelbrotArea.RimReturnPlaneTaylorVisit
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
# Selecting an isolated pair from a cluster with an empty surrounding annulus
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
namespace Moment
variable {A₀ A₁ : ℝ} {β₀ : ℕ → ℂ} {β₂ : Fin (N+1) → ℂ}
open FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
variable {g₀ g₁ : ℕ → ℂ}
public lemma inner (Ω : Source c k r ρ A B δ) (m : i ≤ k) :
    1/A ≤ ‖point c k i‖ := by
  have p := norm_pos_iff.mpr (Ω.returns.no_center k)
  have q := one_pos.trans_le Ω.norm
  rw [point,norm_div,div_le_div_iff₀ q p,Ω.final]
  linarith only [Ω.earlier _ m]

public lemma close (Ω : Source c k r ρ A B δ) (m : i ≤ k)
    (u : dist (point c k i) x ≤ d) (v : dist (point c k j) x ≤ d) :
    fraction c i j ≤ 2*d*A := by
  have p := norm_pos_iff.mpr (Ω.returns.no_center k)
  have q := norm_pos_iff.mpr (Ω.returns.no_center i)
  have h : dist (point c k i) (point c k j) ≤ 2*d := by
    linarith only [u,v,dist_comm x (point c k j),dist_triangle (point c k i) x (point c k j)]
  rw [point,point,dist_eq_norm,← sub_div,norm_div,div_le_iff₀ p,Ω.final] at h
  rw [fraction,div_le_iff₀ q]
  linarith only [h,mul_le_mul_of_nonneg_left (Ω.earlier i m)
    ((dist_nonneg.trans u) : 0 ≤ d)]

public lemma split (Ω : Source c k r ρ A B δ) (m : j ≤ k)
    (w : i < j) (u : i ∈ visits c k j x d) (v : j ∈ visits c k j x d)
    (b : 2*d ≤ R) (g : visits c k j x d = visits c k j x R) :
    ∃ l ∈ visits c k j x R, ∃ n ∈ visits c k j x R,
      l < n ∧ Single c k l n (min (1/A) (R/2)) ∧ fraction c l n ≤ 2*d*A := by
  obtain ⟨l,t,n,p,e,q⟩ := first_two u v w
  have f := mem_visits.mp t
  have h := mem_visits.mp p
  have L := f.1.trans m
  refine ⟨l,g ▸ t,n,g ▸ p,e,⟨(min_le_left _ _).trans (inner Ω L),?_⟩,
    close Ω L f.2 h.2⟩
  intro j₀ a z
  apply (min_le_right _ _).trans
  by_contra! k₀
  apply z
  apply q _ _ a
  rw [g,mem_visits]
  exact ⟨a.le.trans h.1,by
    linarith only [b,k₀,f.2,dist_triangle (point c k j₀) (point c k l) x]⟩

@[expose] public def moves (c : ℂ) (k j : ℕ) (x : ℂ) (R θ : ℝ) :=
  ∃ l ∈ visits c k j x R, ∃ n ∈ visits c k j x R, l < n ∧
    θ*‖rate c k‖ ≤ ‖velocity c l - velocity c n‖ ∧ velocity c l ≠ velocity c n

public lemma moves.widen (q : moves c k j x d θ) (h : d ≤ R) (p : ε ≤ θ) :
    moves c k j x R ε := by
  have v : visits c k j x d ⊆ visits c k j x R := fun i m ↦
    mem_visits.mpr ⟨(mem_visits.mp m).1,(mem_visits.mp m).2.trans h⟩
  obtain ⟨l,a,n,b,t,g,e⟩ := q
  exact ⟨l,v a,n,v b,t,(mul_le_mul_of_nonneg_right p (norm_nonneg _)).trans g,e⟩

end Moment

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

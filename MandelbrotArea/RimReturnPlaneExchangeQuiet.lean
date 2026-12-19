module

public import MandelbrotArea.RimReturnPlaneExchangeAbsorb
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
# A local criterion expressed only in terms of inverse branches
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
namespace Exchange
open Exterior.Sweep
variable {V A₁ A₂ W₀ : Set ℂ} {h₀ ξ₀ L₀ d₀ M₀ : ℝ} {o : ℂ}
/-- The only points in the reference region U which can be charged. -/
@[expose] public def Arrival (c : ℂ) (U W : Set ℂ) (o : ℂ) (R : ℝ) : Prop :=
  ∀ z ∈ U, ∀ n : ℕ, 0 < n → (quad c)^[n] z ∈ closedBall o R →
    (∀ j, 0 < j → j < n → (quad c)^[j] z ∉ U) → z ∈ W

/-- An extended inverse for each relevant local self-return avoiding U. -/
@[expose] public def Quiet (c : ℂ) (U : Set ℂ) (o : ℂ) (R : ℝ) : Prop :=
  ∀ x h₀, 0 < h₀ → R - dist x o = 1024*h₀ → ∀ z ∈ safe x h₀, ∀ n : ℕ, 0 < n →
    (quad c)^[n] z ∈ spot x h₀ →
    (∀ j, 0 < j → j < n → (quad c)^[j] z ∉ U ∪ ball x h₀) →
    ∃ g, Trip c (core x h₀) (ball x (3*h₀/4)) n g ∧ g ((quad c)^[n] z) = z ∧
      (∀ a ∈ ball x (3*h₀/4), ∀ b ∈ ball x (3*h₀/4), 100000*dist (g a) (g b) ≤ h₀) ∧
      (∀ a ∈ ball x (3*h₀/4), ∀ b ∈ ball x (3*h₀/4),
        100000*‖deriv g a‖^2 ≤ 100001*‖deriv g b‖^2)

public theorem Peak.split (H₁ : Peak F o x R h₀)
    (d : Quiet c U o R) (j : Arrival c U W o R) :
    source c (U ∪ ball x h₀) (spot x h₀) ⊆
      pool c F (core x h₀) (ball x (3*h₀/4)) (spot x h₀) ∪ (W ∪ strip x h₀) := by
  intro z m
  obtain ⟨n,p,t,u⟩ := Exterior.Sweep.first m
  rcases m.1 with a | a
  · have w := H₁.small (core_sub H₁.pos (strip_small H₁.pos (H₁.centre_sub t)))
    exact .inr (.inl (j z a n p w fun i v q h ↦ u i v q (.inl h)))
  by_cases y : z ∈ safe x h₀
  · obtain ⟨g,l,v,s,b⟩ := d _ _ H₁.pos H₁.scale z y n p t u
    exact .inl ⟨n,g,l,H₁.flat (fun _ i ↦ core_sub H₁.pos (l.start i)) s b,_,t,v⟩
  exact .inr (.inr ⟨a,y⟩)

public lemma step_in (p : 0 < h₀) (z : h₀/2 ≤ dist x o) :
    ∃ y, dist y o + h₀/2 = dist x o ∧ dist y x ≤ h₀/2 := by
  have d : 0 < dist x o := by linarith only [p,z]
  let a := h₀/2 / dist x o
  have u : 0 ≤ a := by unfold a; positivity
  have v : a ≤ 1 := (div_le_one d).mpr z
  obtain ⟨y,f,g⟩ := exists_dist_eq x o (sub_nonneg.mpr v) u (sub_add_cancel _ _)
  have e : a*dist x o = h₀/2 := div_mul_cancel₀ _ d.ne'
  rw [dist_comm x] at f
  exact ⟨y,by linarith only [g,e],by linarith only [f,e]⟩

public lemma Peak.weight (H₁ : Peak F o x R h₀) (e : ‖c‖ ≤ 2)
    (b : Budget c 0 F X) (t : 0 ≤ X) (p : closedBall o R ⊆ ball (0:ℂ) 4)
    (m : MeasurableSet U) (v : U ⊆ ball (0:ℂ) 4)
    (n : MeasurableSet W) (w : W ⊆ ball (0:ℂ) 4)
    (d : Quiet c U o R) (j : Arrival c U W o R) :
    (R-dist x o)^2*‖F x‖ ≤
      10^19*((∫ z in W, ‖F z‖) + X) + 2*R^2*‖F o‖ := by
  rcases le_or_gt (h₀/2) (dist x o) with a | a
  · obtain ⟨y,u,k⟩ := step_in H₁.pos a
    exact (H₁.absorb e b t p u k (m.union measurableSet_ball) (union_subset v
      (H₁.small.trans p)) subset_union_right n w (H₁.split d j)).trans
      (le_add_of_nonneg_right (by positivity))
  have h := H₁.floor (z:=o) (mem_ball.mpr (by rw [dist_comm];linarith only [a,H₁.pos]))
  have l := pow_le_pow_left₀ (show 0 ≤ R-dist x o by linarith only [H₁.scale,H₁.pos])
    (sub_le_self _ dist_nonneg) 2
  have r : 0 ≤ ∫ z in W, ‖F z‖ := integral_nonneg fun _ ↦ norm_nonneg _
  linarith only [t,r,mul_le_mul_of_nonneg_right l (norm_nonneg (F x)),
    mul_le_mul_of_nonneg_left h (sq_nonneg R)]

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

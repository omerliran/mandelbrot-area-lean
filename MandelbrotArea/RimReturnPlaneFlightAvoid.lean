module

public import MandelbrotArea.RimReturnPlaneFlightLength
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
# Compactness turns one missing limiting circle into a uniform gap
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
open Punctured
variable {r₁ : ι → ℝ} {U₁ : ι → Set ℂ}
variable {Γ : ℝ → ℝ}
namespace Duration
variable {K₀ L₁ : ℝ} {s₀ : ℂ} {τ₁ : ι → ℕ} {G₀ Y₀ : ι → ℂ → ℂ}
open Sweep.LimitPosts
variable {S₀ : ℝ → ℕ → Prop} {Q : ℕ → Prop}

public lemma uniform_compact {α : Type} [PseudoMetricSpace α] {D : Set α}
    {U : α → ι → ℝ → Prop} (p : IsCompact D)
    (h : ∀ x ∈ D, ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in l, ∀ y ∈ ball x r,
      ∀ ε : ℝ, ε ≤ r → U y i ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in l, ∀ y ∈ D, U y i δ := by
  choose r a H using fun x : D ↦ h x x.property
  let V := fun x : D ↦ ball x.val (r x)
  obtain ⟨I,F⟩ := p.elim_finite_subcover V (fun _ ↦ isOpen_ball) (fun x m ↦
    mem_iUnion.mpr ⟨⟨x,m⟩,mem_ball_self (a _)⟩)
  have A : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ I, δ ≤ r x := by
    by_cases g : I.Nonempty
    · obtain ⟨x,_,j⟩ := I.exists_min_image r g
      exact ⟨_,a x,j⟩
    exact ⟨1,one_pos,fun x i ↦ (g ⟨x,i⟩).elim⟩
  obtain ⟨δ,q,b⟩ := A
  have J : ∀ᶠ i in l, ∀ x ∈ I, ∀ y ∈ V x, ∀ ε : ℝ, ε ≤ r x → U y i ε :=
    (I.eventually_all).mpr (fun x _ ↦ H x)
  refine ⟨δ,q,?_⟩
  filter_upwards [J] with i j
  intro y m
  obtain ⟨x,g,v⟩ := mem_iUnion₂.mp (F m)
  exact j x g y v _ (b x g)

public lemma clear_radius (L : Ultrafilter ι) (p : 0 < r)
    (u : r ∉ (fun z ↦ dist z x) '' postLimit (L:Filter ι) c κ₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in (L:Filter ι), ∀ j : ℕ,
      δ ≤ |dist (critical j c / critical (κ₀ i) c) x - r| := by
  let U := fun z i ε ↦ ∀ j : ℕ, ε ≤ dist (critical j c / critical (κ₀ i) c) z
  have H (z) (m : z ∈ sphere x r) : ∃ w : ℝ, 0 < w ∧ ∀ᶠ i in (L:Filter ι), ∀ y ∈ ball z w,
      ∀ ε : ℝ, ε ≤ w → U y i ε := by
    have v : z ∉ postLimit (L:Filter ι) c κ₀ := fun n ↦ u ⟨z,n,mem_sphere.mp m⟩
    obtain ⟨w,e,f⟩ := not_forall.mp v |>.imp fun _ g ↦ not_imp.mp g
    refine ⟨w/2,half_pos e,?_⟩
    filter_upwards [Ultrafilter.eventually_not.mpr f] with i h
    intro y a ε l j
    have g : w < dist (critical j c / critical (κ₀ i) c) z :=
      lt_of_not_ge (fun q ↦ h ⟨j,q⟩)
    linarith only [g,l,mem_ball.mp a,dist_triangle (critical j c / critical (κ₀ i) c) y z]
  obtain ⟨δ,a,G⟩ := uniform_compact (U:=U) (isCompact_sphere x r) H
  refine ⟨min r δ,lt_min p a,?_⟩
  filter_upwards [G] with i j
  intro n
  let y := critical n c/critical (κ₀ i) c
  rcases eq_or_ne y x with b|b
  · change min r δ ≤ |dist y x - r|
    rw [b,dist_self,zero_sub,abs_neg,abs_of_pos p]
    exact min_le_left _ _
  obtain ⟨z,m,h⟩ := shift_circle (mem_sphere.mpr (rfl : dist y x = _)) (dist_pos.mpr b) p.le
  rw [Real.dist_eq,abs_sub_comm,dist_comm z] at h
  exact (min_le_right _ _).trans ((j z m n).trans_eq h)

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

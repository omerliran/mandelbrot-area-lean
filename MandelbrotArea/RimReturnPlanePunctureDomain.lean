module

public import MandelbrotArea.RimReturnPlanePunctureScattered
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
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Removing countably many points from a connected open domain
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
public theorem disk (e : E.Countable) (x : ℂ) (p : 0 < r) :
    IsPreconnected (ball x r \ E) := by
  let F : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall x r
  have s : F.source = univ := OpenPartialHomeomorph.univBall_source x r
  have t : F.target = ball x r := OpenPartialHomeomorph.univBall_target x p
  have j : Injective F := injOn_univ.mp (s ▸ F.injOn)
  have v := (e.preimage j).isConnected_compl_of_one_lt_rank (by simp)
  have a : (F ⁻¹' E)ᶜ ⊆ F.source := by rw [s]; exact subset_univ _
  have g := v.2.image F (F.continuousOn.mono a)
  have h : F '' (F ⁻¹' E)ᶜ = ball x r \ E := by
    ext y
    constructor
    · rintro ⟨z,m,rfl⟩
      exact ⟨t ▸ F.map_source (a m),m⟩
    intro m
    have b : y ∈ F.target := t.symm ▸ m.1
    exact ⟨F.symm y,fun q ↦ m.2 ((F.right_inv b) ▸ (show F (F.symm y) ∈ E from q)),
      F.right_inv b⟩
  rwa [h] at g

public theorem remove (o : IsOpen W) (k : IsPreconnected W) (e : E.Countable) :
    IsPreconnected (W \ E) := by
  let S := W \ E
  intro U V h j R a b
  have L : W ⊆ closure (S ∩ U) ∪ closure (S ∩ V) := by
    rw [← closure_union,← inter_union_distrib_left]
    intro z m
    exact mem_closure_iff_frequently.mpr
      ((thick o e m).mono fun _ w ↦ ⟨w,R w⟩)
  have Y (T : Set ℂ) (m : (S ∩ T).Nonempty) : (W ∩ closure (S ∩ T)).Nonempty := by
    obtain ⟨z,w⟩ := m
    exact ⟨z,w.1.1,subset_closure w⟩
  obtain ⟨x,m,q,w⟩ := isPreconnected_closed_iff.mp k _ _ isClosed_closure isClosed_closure
    L (Y U a) (Y V b)
  obtain ⟨r,p,u⟩ := Metric.isOpen_iff.mp o _ m
  have i : ball x r \ E ⊆ S := fun _ d ↦ ⟨u d.1,d.2⟩
  have H (T : Set ℂ) (g : x ∈ closure (S ∩ T)) : ((ball x r \ E) ∩ T).Nonempty := by
    obtain ⟨z,d,l⟩ := Metric.mem_closure_iff.mp g r p
    exact ⟨z,⟨mem_ball.mpr (by rwa [dist_comm]),d.1.2⟩,d.2⟩
  obtain ⟨z,l,f⟩ := disk e x p U V h j (i.trans R) (H U q) (H V w)
  exact ⟨z,i l,f⟩

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

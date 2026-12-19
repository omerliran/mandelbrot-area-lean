module

public import MandelbrotArea.RimReturnPlaneSurvivorCoverage
public import MandelbrotArea.RimReturnPatch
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
# Inverse charts centered at arbitrary orbit endpoints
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
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Reach
namespace Survivor
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}


/-- A univalent pullback centered at the actual endpoint y. No
assumption that y is a critical point is made. -/
public structure BranchAt (c y : ℂ) (R : ℝ) (i : ℕ) (f g : ℂ → ℂ) : Prop where
  target : Univalent.Sheet f
  base : f 0 = 0
  bound : MapsTo f Renorm.disk (ball 0 (1024*R))
  source : Univalent.Sheet g
  solves : ∀ z ∈ Renorm.disk, (quad c)^[i] (g z) = y + f z

namespace BranchAt

public lemma start (c y : ℂ) (p : 0 < R) :
    ∃ f g, BranchAt c y R 0 f g ∧ g 0 = y ∧ ‖deriv f 0‖ = 1024*R := by
  obtain ⟨f,a,_,d⟩ := Carve.start c p (empty_subset _)
  exact ⟨f,fun t ↦ y + f t,
    ⟨a.target,a.base,a.bound,⟨fun t m ↦ analyticAt_const.add (a.source.ana t m),
    fun _ m _ l h ↦ a.source.inj m l (add_left_cancel h)⟩,fun _ _ ↦ rfl⟩,
    by simp only [a.base,add_zero],d⟩

variable (h₁ : BranchAt c y R i f g)
include h₁

public lemma center : (quad c)^[i] (g 0) = y := by rw [h₁.solves _ Charts.center_mem,h₁.base,add_zero]

public lemma inside (j : z ∈ g '' Renorm.disk) :
    (quad c)^[i] z ∈ ball y (1024*R) := by
  obtain ⟨u,t,rfl⟩ := j
  rw [h₁.solves _ t,mem_ball,dist_eq_norm,add_sub_cancel_left,← mem_ball_zero_iff]
  exact h₁.bound t

public lemma cut (b : Trim v φ) : BranchAt c y R i (f ∘ φ) (g ∘ φ) :=
  ⟨b.remaining h₁.target,by rw [comp_apply,b.zero,h₁.base],
    h₁.bound.comp b.into,b.remaining h₁.source,fun _ j ↦ h₁.solves _ (b.into j)⟩

public lemma misses (b : Trim v φ) (m : v ∈ Renorm.disk) (e : g v = c) :
    c ∉ (g ∘ φ) '' Renorm.disk := by
  rintro ⟨w,q,t⟩
  have j := h₁.source.inj (b.into q) m (t.trans e.symm)
  have r := b.avoids _ q
  rw [j,dist_self] at r
  linarith only [r,mem_ball_zero_iff.mp m]

public lemma up (a : c ∉ g '' Renorm.disk) (b : quad c z = g 0) :
    ∃ G, BranchAt c y R (i+1) f G ∧ G 0 = z := by
  have d : AnalyticOnNhd ℂ (fun t ↦ g t-c) Renorm.disk :=
    fun _ m ↦ (h₁.source.ana _ m).sub analyticAt_const
  have q : ∀ t ∈ Renorm.disk, g t-c ≠ 0 := fun t m e ↦ a ⟨t,m,sub_eq_zero.mp e⟩
  obtain ⟨G,v,w,u⟩ := (Shape.disk_patch 0 1).choose d q Charts.center_mem
    (show g 0-c = z^2 by rw [← b,quad,add_sub_cancel_right])
  have H (t : ℂ) (m : t ∈ Renorm.disk) : quad c (G t) = g t :=
    by rw [quad,← u _ m,sub_add_cancel]
  refine ⟨G,⟨h₁.target,h₁.base,h₁.bound,⟨v,?_⟩,?_⟩,w⟩
  · exact fun _ m _ j e ↦ h₁.source.inj m j (by rw [← H _ m,← H _ j,e])
  exact fun _ m ↦ by rw [iterate_succ_apply,H _ m,h₁.solves _ m]

end BranchAt

end Survivor

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

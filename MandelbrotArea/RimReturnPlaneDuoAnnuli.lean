module

public import MandelbrotArea.RimReturnPlaneDuoFocus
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
# The full limiting orbit visits every small annulus of fixed aspect ratio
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
namespace Duo
variable {l₁ l₂ i₁ i₂ j₁ j₂ : ℕ} {Z : Set ℂ} {C₀ C₁ : ℝ}

variable {Q : ℕ → ℕ → Prop}

/-- The full limiting orbit meets every sufficiently small annulus of
this fixed aspect ratio about the limiting collision. -/
public theorem Focused.annuli (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (h : Focused (L:Filter ι) c κ₀ B T η Q x) :
    ∃ r C : ℝ, 0 < r ∧ 1 < C ∧ ∀ d : ℝ, 0 < d → d ≤ r →
      ∃ z ∈ postLimit (L:Filter ι) c κ₀, d ≤ dist z x ∧ dist z x ≤ C*d := by
  obtain ⟨A,v,F⟩ := FlightWindow.source b
  have a := one_pos.trans_le v
  have y := one_pos.trans_le t
  let K := 128*T^2*A/η
  have q : 0 < K := by unfold K;positivity
  let C := 2*K+2
  have z : 1 < C := by unfold C;linarith
  refine ⟨η/(256*T*A)/2,C,by positivity,z,?_⟩
  intro d p w
  by_contra! u
  let S := closedBall x (C*d) \ ball x d
  have k : IsCompact S := (isCompact_closedBall x (C*d)).diff isOpen_ball
  have W : S ⊆ (postLimit (L:Filter ι) c κ₀)ᶜ := by
    intro z g i
    exact (u z i (le_of_not_gt (fun m ↦ g.2 (mem_ball.mpr m)))).not_ge (mem_closedBall.mp g.1)
  obtain ⟨δ,j,H⟩ := clear_compact L k W
  obtain ⟨v,V,o,i,n,g,_,G⟩ := (H.and (h _ (half_pos p))).exists
  have Ω := F s o (norm_nonneg _)
  obtain ⟨m,_,c₁,c₂⟩ := Revisit.annulus Ω t e g (show 0 < 2*d by positivity)
    (by linarith only [w])
  let l := i+m*(n-i)
  have D : Moment.point c (κ₀ v) l ∈ S := by
    refine ⟨mem_closedBall.mpr ?_,?_⟩
    · apply (dist_triangle _ (Moment.point c (κ₀ v) i) _).trans
      unfold C K l
      linarith only [c₂,G,p]
    intro d₀
    have A₁ := dist_triangle_right (Moment.point c (κ₀ v) l) (Moment.point c (κ₀ v) i) x
    have u₀ := mem_ball.mp d₀
    unfold l at A₁ u₀
    linarith only [A₁,u₀,G,c₁,p]
  have E : δ ≤ dist (Moment.point c (κ₀ v) l) (Moment.point c (κ₀ v) l) := V _ D l
  rw [dist_self] at E
  exact j.not_ge E

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

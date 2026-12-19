module

public import MandelbrotArea.RimReturnPlaneSurvivorTotal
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
# Pulling an observation disk through every encounter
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

/-- The needed depth and avoidance information only at one resolution. -/
public structure Segment (c y z : ℂ) (k n : ℕ) (A R : ℝ) : Prop where
  target : (quad c)^[n] z = y
  positive : 0 < A
  size : 1024*R ≤ ‖y‖
  away : ∀ a < n, 10^103*‖critical k c‖^2 ≤ A*‖(quad c)^[a] z‖^2
  depth : ∀ i : ℕ, critical i c ∈ ball y (1024*R) → After c k A i

public lemma Segment.price (s : Segment c y z k n A R) (l : i < n)
    (h : BranchAt c y R i f g) (m : g 0 = (quad c)^[n-i] z)
    (b : v ∈ Renorm.disk) (w : g v = c) :
    Encounter c y z n R i g v := by
  have D := s.depth i (by rw [critical_eq];exact h.inside ⟨_,b,w⟩)
  refine ⟨⟨_,h⟩,l,m,b,w,h.rim s.size b w s.positive ?_ D⟩
  rw [m,show n-i=n-(i+1)+1 by omega,iterate_succ_apply',quad,dist_eq_norm,
    add_sub_cancel_right,norm_pow]
  exact s.away _ (by omega)

public lemma Segment.cut (s : Segment c y z k n A R) (l : i < n)
    (h : BranchAt c y R i f g) (m : g 0 = (quad c)^[n-i] z)
    (b : total c y z n R i B)
    (d : 1024*R ≤ ‖deriv f 0‖+2048*R*B) :
    ∃ C f g, total c y z n R (i+1) C ∧ BranchAt c y R i f g ∧
      g 0 = (quad c)^[n-i] z ∧ 1024*R ≤ ‖deriv f 0‖+2048*R*C ∧ c ∉ g '' Renorm.disk := by
  by_cases a : c ∈ g '' Renorm.disk
  · obtain ⟨v,u,q⟩ := a
    have e := s.price l h m u q
    obtain ⟨φ,F⟩ := trim (by linarith only [e.rim] : 1/2 ≤ ‖v‖) (mem_ball_zero_iff.mp u)
    refine ⟨_,_,_,b.add e,h.cut F,by rw [comp_apply,F.zero,m],?_,h.misses F u q⟩
    unfold Univalent.Punctured.loss
    linarith only [d,F.deriv_loss h.target h.bound h.base]
  exact ⟨_,_,_,b.skip,h,m,d,a⟩

public theorem Segment.through (s : Segment c y z k n A R) (p : 0 < R) (l : i ≤ n) :
    ∃ C f g, total c y z n R i C ∧ BranchAt c y R i f g ∧
      g 0 = (quad c)^[n-i] z ∧ 1024*R ≤ ‖deriv f 0‖+2048*R*C := by
  induction i with
  | zero =>
    obtain ⟨f,g,H,M,E⟩ := BranchAt.start c y p
    exact ⟨0,f,g,total.zero ..,H,by rw [M,Nat.sub_zero,s.target],by rw [E,mul_zero,add_zero]⟩
  | succ i ih =>
    obtain ⟨B,f,g,b,h,m,d⟩ := ih (by omega)
    obtain ⟨C,F,G,U,V,W,X,Y⟩ := s.cut l h m b d
    obtain ⟨t,a,e⟩ := V.up (z:=(quad c)^[n-(i+1)] z) Y (by
      rw [W,show n-i=n-(i+1)+1 by omega,iterate_succ_apply'])
    exact ⟨C,F,t,U,a,e,X⟩

end Survivor

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

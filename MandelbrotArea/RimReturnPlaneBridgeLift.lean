module

public import MandelbrotArea.RimReturnPlaneBridgeCarry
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
# A bounded number of visits anywhere on an analytic disk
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
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
open Continuation Duo
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

/-- Convert a prepared system of cuts to an actual inverse disk.
The target region is allowed to include zero. -/
public theorem Ready.lift (B₀ : Ready c x z χ W u n R τ ε δ)
    (H : Univalent.Sheet χ) (v : 0 < R) (w : W ⊆ ball 0 R)
    (n₀ : 0 < n) (J : (quad c)^[n] z = χ 0) :
    ∃ G, Lift c G (χ 0) n (‖deriv χ 0‖/8) ∧ G (χ 0) = z := by
  obtain ⟨φ,g,D,f,P,K,U⟩ := B₀.carry H v w J le_rfl
  have e : 1/2 ≤ ‖deriv φ 0‖ := by linarith only [B₀.small,B₀.total K,U]
  have o := norm_pos_iff.mpr (H.inj.deriv_ne_zero isOpen_ball Charts.center_mem
    (H.ana _ Charts.center_mem))
  let F := χ ∘ φ
  have j₁ : Univalent.Sheet F :=
    ⟨fun _ m ↦ (H.ana _ (f.unit.into m)).comp (f.unit.ana _ m),
      fun _ l _ d q ↦ f.branch.target.inj l d (congrArg (fun t ↦ t-χ 0) q)⟩
  have T : ball (χ 0) (‖deriv χ 0‖/8) ⊆ F '' Renorm.disk := by
    have G := koebe_quarter j₁.ana j₁.inj
    have d : F 0 = χ 0 := by unfold F; rw [comp_apply,f.unit.zero]
    rw [d] at G
    refine (ball_subset_ball ?_).trans G
    unfold F
    rw [deriv_comp _ (H.ana _ (f.unit.into Charts.center_mem)).differentiableAt
      (f.unit.ana _ Charts.center_mem).differentiableAt,norm_mul,f.unit.zero]
    linarith only [mul_le_mul_of_nonneg_left e o.le]
  have X := DiskMap.of_bij j₁.ana j₁.inj.bijOn_image
  let Y := invFunOn F Renorm.disk
  refine ⟨g ∘ Y,⟨n₀,by positivity,?_,?_⟩,?_⟩
  · intro y a
    exact (f.branch.source.ana _ (invFunOn_pos (T a)).1).comp (X.inverse _ (T a))
  · intro y a
    rw [comp_apply,f.solves (invFunOn_pos (T a)).1]
    exact (invFunOn_pos (T a)).2
  have t₀ : Y (χ 0) = 0 := by
    have w₁ := invFunOn_pos (T (mem_ball_self (by positivity)))
    apply j₁.inj w₁.1 Charts.center_mem
    rw [w₁.2,show F 0 = χ 0 by unfold F; rw [comp_apply,f.unit.zero]]
  rw [comp_apply,t₀,P,Nat.sub_self,iterate_zero_apply]

/-- A test point anywhere in a compact part of an analytic disk
suffices. The visit count refers only to the chart region, with
no time limit on the segment that is being lifted. -/
public theorem chart_lift (b : 1 ≤ B) (a : 0 < α) (p : 0 < r) (l : r < 1) (N : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c x z : ℂ} {k n : ℕ} {R : ℝ} {W : Set ℂ} {χ : ℂ → ℂ},
      InfiniteReturns c → Shielded c k B → 0 < R → W ⊆ ball 0 R →
      0 ∉ W → Univalent.Sheet χ → MapsTo χ Renorm.disk W → x ∈ χ '' ball 0 r →
      (∀ j : ℕ, critical j c ∈ W → After c k A j) →
      (visits c x W n).card ≤ N → Avoid c (critical k c) z n α →
      0 < n → (quad c)^[n] z = χ 0 →
      ∃ G, Lift c G (χ 0) n (‖deriv χ 0‖/8) ∧ G (χ 0) = z := by
  obtain ⟨A,L,Z⟩ := prepare b a p l N
  refine ⟨A,L,?_⟩
  intro c x z k n R W χ s h v w m H t u d q j n₀ J
  obtain ⟨τ,ε,δ,B₀⟩ := Z s h v w m t u d q j
  exact B₀.lift H v w n₀ J

end Bridge
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

module

public import MandelbrotArea.RimReturnPlaneBridgeShift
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
# An inverse branch over a disk in analytic coordinates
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

/-- Keep the successive normalized changes of coordinates separate
from the fixed chart whose image avoids zero. -/
public structure Track (c : ℂ) (χ : ℂ → ℂ) (R : ℝ) (i : ℕ)
    (φ g : ℂ → ℂ) : Prop where
  unit : Pointed φ
  branch : BranchAt c (χ 0) R i (fun t ↦ χ (φ t) - χ 0) g

public lemma Track.start (c : ℂ) (H : Univalent.Sheet χ) (p : 0 < R)
    (v : MapsTo χ Renorm.disk (ball 0 R)) : Track c χ R 0 id χ := by
  refine ⟨⟨fun _ _ ↦ analyticAt_id,fun _ t ↦ t,rfl⟩,
    ⟨⟨fun _ m ↦ (H.ana _ m).sub analyticAt_const,
      fun _ a _ b e ↦ H.inj a b (sub_left_injective e)⟩,sub_self _,?_,H,?_⟩⟩
  · intro t m
    apply mem_ball_zero_iff.mpr
    apply (norm_sub_le _ _).trans_lt
    rw [id_eq]
    linarith only [mem_ball_zero_iff.mp (v m),mem_ball_zero_iff.mp (v Charts.center_mem),p]
  intro t _
  simp

namespace Track
variable (hT : Track c χ R i φ g)
include hT

public lemma solves (m : w ∈ Renorm.disk) : (quad c)^[i] (g w) = χ (φ w) := by
  rw [hT.branch.solves _ m,add_sub_cancel]

public lemma over (a : MapsTo χ Renorm.disk W) (b : x ∈ g '' Renorm.disk) :
    (quad c)^[i] x ∈ W := by
  obtain ⟨w,m,rfl⟩ := b
  rw [hT.solves m]
  exact a (hT.unit.into m)

public lemma clear (a : MapsTo χ Renorm.disk W) (z : 0 ∉ W) (b : x ∈ g '' Renorm.disk)
    (l : j ≤ i) : (quad c)^[j] x ≠ 0 := by
  rcases l.eq_or_lt with rfl|m
  · exact fun e ↦ z (e ▸ hT.over a b)
  exact hT.branch.omitted b m

public lemma cut (b : Trim v ψ) : Track c χ R i (φ ∘ ψ) (g ∘ ψ) :=
  ⟨⟨fun _ m ↦ (hT.unit.ana _ (b.into m)).comp (b.sheet.ana _ m),
      hT.unit.into.comp b.into,by rw [comp_apply,b.zero,hT.unit.zero]⟩,
    hT.branch.cut b⟩

public lemma up (a : c ∉ g '' Renorm.disk) (b : quad c z = g 0) :
    ∃ G, Track c χ R (i+1) φ G ∧ G 0 = z := by
  obtain ⟨G,H,m⟩ := hT.branch.up a b
  exact ⟨G,⟨hT.unit,H⟩,m⟩

public lemma cut_price (b : Trim v ψ) :
    ‖deriv φ 0‖ ≤ ‖deriv (φ ∘ ψ) 0‖ + 2*Univalent.Punctured.loss v := by
  rw [deriv_comp _ (hT.unit.ana _ (b.into Charts.center_mem)).differentiableAt
    (b.sheet.ana _ Charts.center_mem).differentiableAt,norm_mul,b.zero]
  unfold Univalent.Punctured.loss
  linarith only [b.loss,mul_le_mul_of_nonneg_right hT.unit.slope (sub_nonneg.mpr b.upper)]

end Track

end Bridge
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

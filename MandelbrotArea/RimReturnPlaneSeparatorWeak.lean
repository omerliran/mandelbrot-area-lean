module

public import MandelbrotArea.RimReturnPlaneSeparatorAncestor
public import MandelbrotArea.RimReturnPlaneSeparatorUniform
public import MandelbrotArea.RimReturnGapPacketFraction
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
# Weak returns with short strong pieces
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
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span
open Punctures.Contacts

open Gap.ContactsAtScale

/-- A split where only the shorter of the two visits must have
a uniformly positive full derivative. -/
public structure Slice (c : ℂ) (k i m : ℕ) (T η : ℝ) : Prop where
  size : ‖critical i c‖ ≤ T*‖critical k c‖
  other : ‖critical m c‖ ≤ T*‖critical k c‖
  floor : η ≤ ‖dyn c (m+1)‖
  order : m ≤ i
  time : m+1+i = k

/-- At weak returns one may prescribe any fixed upper fraction on
the length removed. The output scale and floor are independent of
that fraction. -/
public theorem weak (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B) :
    ∃ T θ : ℝ, 1 ≤ T ∧ 0 < θ ∧ ∀ N : ℕ, ∃ e : ℝ, 0 < e ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, Shielded c k B → ‖dyn c (k+1)‖ ≤ e →
        ∃ i m, Slice c k i m T θ ∧ N*(m+1) ≤ k+1 ∧
          proximity c i < (1+δ)*proximity c k := by
  obtain ⟨T,η,θ,t,p,q,F⟩ := ancestor s b (by norm_num : (1:ℝ) ≤ 2)
  refine ⟨T,θ,t,q,?_⟩
  intro N
  obtain ⟨e,o,G⟩ := Sweep.Packet.shielded (max 2 N) b le_rfl one_pos
  refine ⟨e,o,?_⟩
  intro δ d
  filter_upwards [Portion.uniform s f d b t p] with k U h a
  obtain ⟨j,_,W,_,J,_⟩ := G s h le_rfl a (by rw [one_mul])
  have L := (Nat.mul_le_mul_right _ (le_max_left 2 N)).trans W
  have A : ‖critical j c‖ ≤ 2*‖critical k c‖ := by
    have Y := dist_triangle (critical j c) (critical k c) 0
    rw [dist_zero_right,dist_zero_right] at Y
    linarith only [Y,J]
  obtain ⟨m,r,i,Z,M,H⟩ := F h (show j < k by omega) A
  have I := Z.time
  have O : m ≤ i := by omega
  refine ⟨i,m,⟨Z.size,M,H,O,I⟩,?_,U _ _ _ Z le_rfl O (by omega)⟩
  exact (Nat.mul_le_mul (le_max_right ..) (Nat.succ_le_succ r)).trans W

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

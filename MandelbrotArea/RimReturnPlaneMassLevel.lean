module

public import MandelbrotArea.RimReturnPlaneMassRecord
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

/-!
# A record at an arbitrarily large fixed multiple of the return radius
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
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

/-- The first crossing below a chosen level is preceded by a record
minimum in a fixed larger band. Its width is allowed to depend on
the level but not on the time. -/
public theorem prior_minimum (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (a : 1 ≤ A) :
    ∃ T d : ℝ, 1 ≤ T ∧ 0 < d ∧ ∀ {k : ℕ}, Shielded c k B →
      ‖critical k c‖ < d →
      ∃ h < k, (∀ j ≤ h, ‖critical h c‖ ≤ ‖critical j c‖) ∧
        A*‖critical k c‖ < ‖critical h c‖ ∧ ‖critical h c‖ ≤ T*‖critical k c‖ := by
  let C := 256*scaleCost*(A^2*B)^2
  obtain ⟨L,p,H⟩ := ExteriorLift.shallow s.exceptional_mem.2 f (le_max_left 1 C)
  obtain ⟨N,g⟩ := eventually_atTop.mp H
  obtain ⟨m,_,M⟩ := Finset.exists_min_image (Finset.range (N+1))
    (fun n ↦ ‖critical n c‖) ⟨0,Finset.mem_range.mpr (by omega)⟩
  have y := one_pos.trans_le a
  have t : 1 ≤ L := by linarith only [p]
  refine ⟨L*A,‖critical m c‖/A,one_le_mul_of_one_le_of_one_le t a,
    div_pos (norm_pos_iff.mpr (s.no_center _)) y,?_⟩
  intro k U q
  have X : ∃ n, ‖critical n c‖ ≤ A*‖critical k c‖ :=
    ⟨k,le_mul_of_one_le_left (norm_nonneg _) a⟩
  let n := Nat.find X
  have w : ‖critical n c‖ ≤ A*‖critical k c‖ := Nat.find_spec X
  have u : n ≤ k := Nat.find_min' X (le_mul_of_one_le_left (norm_nonneg _) a)
  have V : N < n := by
    by_contra! e
    exact ((lt_div_iff₀' y).mp q).not_ge ((M n (Finset.mem_range.mpr (by omega))).trans w)
  have D : ‖dyn c (n+1)‖ ≤ C := PhaseTube.shielded_slope s.exceptional_mem.2
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ a) b) (transfer_shield U u w)
  obtain ⟨i,l,Y⟩ := g n V.le (D.trans (le_max_right ..))
  obtain ⟨h,I,J⟩ := Finset.exists_min_image (Finset.range n)
    (fun j ↦ ‖critical j c‖) ⟨i,Finset.mem_range.mpr l⟩
  have Q := Finset.mem_range.mp I
  refine ⟨h,Q.trans_le u,fun j a ↦ J j (Finset.mem_range.mpr (a.trans_lt Q)),
    lt_of_not_ge (Nat.find_min X Q),?_⟩
  rw [mul_assoc]
  exact (J i (Finset.mem_range.mpr l)).trans (Y.le.trans
    (mul_le_mul_of_nonneg_left w (zero_le_one.trans t)))

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

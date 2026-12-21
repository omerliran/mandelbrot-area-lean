module

public import MandelbrotArea.RimReturnPlaneCouplingInverse
public import MandelbrotArea.SurgeryRootFloorEarlierVisits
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

import Mathlib.Analysis.Complex.Liouville
/-!
# Bounds using total velocity and radius alone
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

namespace Clear
namespace Response
open Clear.Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}
variable {A₀ : Finset ℂ} {I₁ : Finset ℕ}

variable {Z Y₀ : ℕ → ℂ}

namespace Intervals

variable {S₀ : ℕ → ℂ} {U₀ V₀ R₀ A₅ : ℕ → ℝ}
variable {I₂ I₃ : Finset (ℕ × ℕ)} {g₀ : ℕ × ℕ → ℝ}

namespace Allowance

variable {T₀ : ℕ → ℝ}

namespace Concentration
open Coupling

/-- Q is in velocity units. These two bounds suffice even when
individual partial sums are very large. -/
public structure Control (c : ℂ) (k : ℕ) (Q θ : ℝ) : Prop where
  pos : 0 < Q
  total : speeds c k ≤ Q
  radius : θ ≤ Q*proximity c k

public lemma each (h : Control c k K θ) (I : i ≤ k) : ‖velocity c i‖ ≤ K :=
  (Finset.single_le_sum (f:=fun j ↦ ‖velocity c j‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le I))).trans h.total

public lemma eliminate_distance (b : 1 ≤ B) :
    ∃ θ > (0:ℝ), ∀ {c : ℂ} {k : ℕ} {K : ℝ},
      InfiniteReturns c → Shielded c k B → 0 < K → speeds c k ≤ K →
      moment c k ≤ ‖critical k c‖^2*K^2 → Control c k K θ := by
  obtain ⟨θ,p,H⟩ := velocity_test b
  refine ⟨θ,p,?_⟩
  intro c k K s U a D Y
  have t := sq_pos_of_pos (norm_pos_iff.mpr (s.no_center k))
  have X : ‖critical k c‖^2 * moment c k ≤ (‖critical k c‖^2*K)^2 := by
    linarith only [mul_le_mul_of_nonneg_left Y t.le]
  have G := H s U le_rfl (mul_pos t a) (mul_le_mul_of_nonneg_left D t.le) X
  exact ⟨a,D,le_of_mul_le_mul_right (by linarith only [G]) t⟩

/-- A finite bound on the number of visits carrying a fixed
fraction of Q. -/
public lemma capacity (e : 0 < ε) {N : ℕ} (u : 1 < N*ε)
    (h : Control c k K θ) (G : ∀ i ∈ J₀, i ≤ k ∧ ε*K ≤ ‖velocity c i‖) :
    J₀.card < N := by
  have B : ∑ _i ∈ J₀, ε*K ≤ K := by
    apply le_trans (Finset.sum_le_sum (fun i w ↦ (G i w).2)) _
    apply le_trans _ h.total
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ norm_nonneg _)
    exact fun i x ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (G i x).1)
  rw [Finset.sum_const,nsmul_eq_mul] at B
  by_contra! X
  have L : (N:ℝ) ≤ J₀.card := by exact_mod_cast X
  linarith only [B,mul_le_mul_of_nonneg_right L (mul_pos e h.pos).le,
    mul_lt_mul_of_pos_right u h.pos]
end Concentration
end Allowance
end Intervals
end Response
end Clear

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

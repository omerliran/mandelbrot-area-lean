module

public import MandelbrotArea.RimReturnPlaneSeparatorSlice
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
# Decomposing the full length removed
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

/-- The time removed is an exact sum of N short periods.
Each summand comes from a strong visit on the same scale. -/
public structure SumWindow (c : ℂ) (N k i : ℕ) (T η : ℝ) : Prop where
  size : ‖critical i c‖ ≤ T*‖critical k c‖
  left : k+1 ≤ 2^N*(i+1)
  pieces : ∃ ms : List ℕ, ms.length = N ∧
    (ms.map Nat.succ).sum+i = k ∧
    (∀ m ∈ ms, ‖critical m c‖ ≤ T*‖critical k c‖ ∧ η ≤ ‖dyn c (m+1)‖) ∧
    ∃ m ∈ ms, m ≤ i

public lemma Slice.single (w : Slice c k i m T η) : SumWindow c 1 k i T η := by
  have p := w.order
  have e := w.time
  refine ⟨w.size,by rw [pow_one]; omega,[m],rfl,by simpa using e,?_,m,by simp,p⟩
  simpa using And.intro w.other w.floor

public lemma Slice.extend (w : Slice c k i m T η) (g : SumWindow c N i n A θ)
    (a : 1 ≤ A) : SumWindow c (N+1) k n (A*T) (min η θ) := by
  have p := zero_le_one.trans a
  have Z : ∀ l, ‖critical l c‖ ≤ A*‖critical i c‖ →
      ‖critical l c‖ ≤ A*T*‖critical k c‖ := by
    intro l b
    rw [mul_assoc]
    exact b.trans (mul_le_mul_of_nonneg_left w.size p)
  have r := w.time
  have t := w.order
  obtain ⟨ms,o,u,F,j,l,d⟩ := g.pieces
  refine ⟨Z _ g.size,?_,m::ms,by simp [o],?_,?_,j,List.mem_cons_of_mem m l,d⟩
  · rw [pow_succ',mul_assoc]
    have X := Nat.mul_le_mul_left 2 g.left
    omega
  · rw [List.map_cons,List.sum_cons,add_assoc,u]
    exact r
  intro q h
  rcases List.mem_cons.mp h with rfl|v
  · rw [mul_assoc]
    exact ⟨w.other.trans (le_mul_of_one_le_left ((norm_nonneg _).trans w.other) a),
      (min_le_left ..).trans w.floor⟩
  exact ⟨Z _ (F _ v).1,(min_le_right ..).trans (F _ v).2⟩

public lemma Slice.shield (w : Slice c k i m T η) (y : Shielded c k B) :
    Shielded c i (T^2*B) := by
  intro j l z v
  have := w.time
  apply (pow_le_pow_left₀ (norm_nonneg _) w.size 2).trans
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (y j (by omega) z v) (sq_nonneg _)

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

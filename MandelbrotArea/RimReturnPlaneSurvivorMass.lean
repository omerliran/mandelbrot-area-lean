module

public import MandelbrotArea.RimReturnPlaneSurvivorRounds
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
# Mass controlled by visit count independently of elapsed time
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

/-- A return count controls the mass even with no bound on the
durations, derivatives, or inverse branches. -/
public theorem account (e : ‖c‖ ≤ 2) (b : Budget c 0 F X)
    (m : MeasurableSet U) (q : MeasurableSet E)
    (d : U ⊆ ball (0:ℂ) 4) (a : E ⊆ ball (0:ℂ) 4) (n : ℕ) :
    (∫ z in E, ‖F z‖) ≤ (∫ z in level c U E n, ‖F z‖) +
      (n:ℝ)*((∫ z in U, ‖F z‖)+X) := by
  induction n with
  | zero => simp only [level,Nat.cast_zero,zero_mul,add_zero,le_refl]
  | succ n ih =>
    have h := level.subset (c:=c) (U:=U) (E:=E) n
    have j := Exterior.Sweep.sweep e b (q.union m) (union_subset a d)
      (level.measurable m q n) (h.trans subset_union_left)
    let A := Exterior.Sweep.source c (E ∪ U) (level c U E n)
    have r : A ⊆ ball (0:ℂ) 4 := inter_subset_left.trans (union_subset a d)
    have y : A ⊆ level c U E (n+1) ∪ U := fun _ i ↦
      or_iff_not_imp_right.mpr fun v ↦ ⟨i,v⟩
    have Z := Exterior.Sweep.mono b.integrable y
    have g : Disjoint (level c U E (n+1)) U := disjoint_left.mpr fun _ u ↦ u.2
    rw [Exterior.Sweep.add b.integrable m g,Exterior.Sweep.exact_mass r,
      Exterior.Sweep.exact_mass ((level.subset _).trans a),Exterior.Sweep.exact_mass d] at Z
    rw [Nat.cast_succ]
    unfold A at Z
    linarith only [ih,j,Z]

public theorem count (e : ‖c‖ ≤ 2) (b : Budget c 0 F X)
    (m : MeasurableSet U) (q : MeasurableSet E)
    (d : U ⊆ ball (0:ℂ) 4) (a : E ⊆ ball (0:ℂ) 4)
    (v : ¬rounds c U E n) :
    (∫ z in E, ‖F z‖) ≤ (n:ℝ)*((∫ z in U, ‖F z‖)+X) := by
  have h : level c U E n = ∅ := eq_empty_iff_forall_notMem.mpr
    fun _ t ↦ v (level.rounds_of t)
  simpa only [h,setIntegral_empty,zero_add] using account e b m q d a n

end Survivor

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

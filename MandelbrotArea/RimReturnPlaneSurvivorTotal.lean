module

public import MandelbrotArea.RimReturnPlaneSurvivorSeparate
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
# Summing all cuts along an arbitrarily long path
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


/-- The cost of all necessary cuts at suffix lengths below m. -/
@[expose] public def total (c y z : ℂ) (n : ℕ) (R : ℝ) (m : ℕ) (B : ℝ) :=
  ∃ (I : Finset ℕ) (G : ℕ → ℂ → ℂ) (V : ℕ → ℂ),
    (∀ i ∈ I, i < m ∧ Encounter c y z n R i (G i) (V i)) ∧
      (∑ i ∈ I, Univalent.Punctured.loss (V i)) = B

namespace total

public lemma zero (c y z : ℂ) (n : ℕ) (R : ℝ) : total c y z n R 0 0 :=
  ⟨∅,fun _ _ ↦ 0,fun _ ↦ 0,fun _ m ↦ (Finset.notMem_empty _ m).elim,Finset.sum_empty⟩

public lemma skip (h : total c y z n R i B) : total c y z n R (i+1) B := by
  obtain ⟨I,G,V,f,q⟩ := h
  exact ⟨I,G,V,fun j m ↦ ⟨Nat.lt_succ_of_lt (f j m).1,(f j m).2⟩,q⟩

public lemma add (h : total c y z n R i B) (e : Encounter c y z n R i g v) :
    total c y z n R (i+1) (B + Univalent.Punctured.loss v) := by
  obtain ⟨I,G,V,t,q⟩ := h
  have a : i ∉ I := fun m ↦ lt_irrefl _ (t _ m).1
  let F := fun j ↦ if j=i then g else G j
  let U := fun j ↦ if j=i then v else V j
  have A (j) (m : j ∈ I) : F j = G j ∧ U j = V j :=
    ⟨ite_eq_right (t j m).1.ne,ite_eq_right (t j m).1.ne⟩
  refine ⟨insert i I,F,U,?_,?_⟩
  · intro j l
    rcases Finset.mem_insert.mp l with rfl|m
    · rw [show F j = g from ite_eq_left rfl,show U j = v from ite_eq_left rfl]
      exact ⟨Nat.lt_succ_self _,e⟩
    rw [(A j m).1,(A j m).2]
    exact ⟨Nat.lt_succ_of_lt (t j m).1,(t j m).2⟩
  rw [Finset.sum_insert a,add_comm,← q,show U i = v from ite_eq_left rfl]
  exact congrArg (· + Univalent.Punctured.loss v) (Finset.sum_congr rfl fun j l ↦ by rw [(A j l).2])

public theorem bound (h : total c y z n R m B) (j : separate c y z n R) : B ≤ 1/100 := by
  obtain ⟨I,G,V,t,rfl⟩ := h
  have f (i) (a : i ∈ I) := (t i a).2
  have H : Univalent.Punctured.Family I c G V := by
    refine ⟨fun i a ↦ ?_,fun i a ↦ mem_ball_zero_iff.mp (f i a).inside,
      fun i a ↦ ?_,fun i a ↦ (f i a).hits,?_⟩
    · obtain ⟨_,b⟩ := (f i a).branch
      exact b.source
    · intro b
      have g := (f i a).rim
      rw [b,norm_zero] at g
      norm_num at g
    intro i a l b e
    rcases e.lt_or_gt with u|u
    · exact (Encounter.both j (f i a) (f l b) u).1
    exact (Encounter.both j (f l b) (f i a) u).2
  exact (H.sum (by norm_num : 0 ≤ (1:ℝ)/10^25) (by norm_num) (fun i a ↦ (f i a).rim)).trans
    (by norm_num)

end total

end Survivor

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

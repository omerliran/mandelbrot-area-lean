module

public import MandelbrotArea.RimReturnPlaneSurvivorOpen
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
# All intervening times avoid the tube and a central disk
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

open Duo Delivery

public theorem gate.stays (j : gate c k i α S) (v : z/critical k c ∈ tube c k i α)
    (w : ∀ a < n, (quad c)^[a] z ∉ physical (critical k c) S) :
    (quad c)^[n] z/critical k c ∈ tube c k i α := by
  induction n with
  | zero => exact v
  | succ n ih =>
    rw [iterate_succ_apply']
    exact j _ (ih (fun a b ↦ w a (Nat.lt_succ_of_lt b))) (w n (Nat.lt_succ_self _))

public lemma gate.missed (j : gate c k i α S)
    (w : ∀ a < n, (quad c)^[a] z ∉ physical (critical k c) S)
    (q : (quad c)^[n] z/critical k c ∉ tube c k i α) (l : m ≤ n) :
    (quad c)^[m] z/critical k c ∉ tube c k i α := by
  intro b
  apply q
  have g : ∀ a < n-m, (quad c)^[a] ((quad c)^[m] z) ∉ physical (critical k c) S := by
    intro a h
    rw [← iterate_add_apply]
    exact w _ (by omega)
  have e := j.stays b g
  rwa [← iterate_add_apply,Nat.sub_add_cancel l] at e

public theorem gate.lower (j : gate c k i α S) (p : 0 < α)
    (w : ∀ a < n, (quad c)^[a] z ∉ physical (critical k c) S)
    (q : (quad c)^[n] z/critical k c ∉ tube c k i α) (l : m < n) :
    Real.sqrt α * ‖critical k c‖ ≤ ‖(quad c)^[m] z‖ := by
  by_contra! e
  apply j.missed w q l
  refine ⟨0,Nat.zero_le _,(quad c)^[m+1] z,?_,rfl⟩
  rw [mem_ball,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
  have f := pow_lt_pow_left₀ e (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rwa [mul_pow,Real.sq_sqrt p.le] at f

/-- Entire paths through the final visit, including both endpoints,
avoid the target and the tube and stay outside a fixed central disk. -/
@[expose] public def passes (c : ℂ) (k i : ℕ) (α : ℝ) (S : Set ℂ)
    (o : ℂ) (r : ℝ) (n : ℕ) :=
  ∃ z : ℂ, ∃ t : ℕ → ℕ, t 0 = 0 ∧ StrictMono t ∧
    (∀ j ≤ n, (quad c)^[t j] z ∈ closedBall (critical k c*o) (‖critical k c‖*r)) ∧
    ∀ j ≤ t n, (quad c)^[j] z ∉ physical (critical k c) S ∧
      (quad c)^[j] z/critical k c ∉ tube c k i α ∧
      Real.sqrt α * ‖critical k c‖ ≤ ‖(quad c)^[j] z‖

public theorem gate.recurrent (j : gate c k i α S) (p : 0 < α)
    (e : ∀ y ∈ closedBall (critical k c*o) (‖critical k c‖*r),
      y/critical k c ∉ tube c k i α)
    (h : rounds c (physical (critical k c) (S ∪ U))
      (closedBall (critical k c*o) (‖critical k c‖*r)) (n+1)) :
    passes c k i α U o r n := by
  obtain ⟨z,t,a,b,d,v⟩ := h
  have V : ∀ m < t (n+1), (quad c)^[m] z ∉ physical (critical k c) S :=
    fun m l w ↦ v m l (image_mono subset_union_left w)
  have q := e _ (d _ le_rfl)
  refine ⟨z,t,a,b,fun i g ↦ d i (Nat.le_succ_of_le g),?_⟩
  intro m u
  have l := u.trans_lt (b (Nat.lt_succ_self _))
  exact ⟨fun r ↦ v _ l (image_mono subset_union_right r),j.missed V q l.le,j.lower p V q l⟩

end Survivor

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

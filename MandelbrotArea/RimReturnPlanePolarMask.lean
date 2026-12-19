module

public import MandelbrotArea.RimReturnPlaneReachCoverage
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
# Clearing the local poles of rational test fields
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
namespace Polar
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

/-- A finite list of possible poles in a disk, including zero.
The number of distinct poles is bounded by the local visit count plus one. -/
@[expose] public def localPoles (c : ℂ) (k : ℕ) (x : ℂ) (r : ℝ) : Finset ℂ :=
  insert 0 ((visits c k k x r).image (Moment.point c k))

public lemma local_count :
    (localPoles c k x r).card ≤ (visits c k k x r).card+1 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le)

public lemma includes (h : i ≤ k) (m : Moment.point c k i ∈ closedBall x r) :
    Moment.point c k i ∈ localPoles c k x r :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (mem_visits.mpr ⟨h,mem_closedBall.mp m⟩))

@[expose] public def mask (A₀ : Finset ℂ) (z : ℂ) : ℂ := ∏ w ∈ A₀, (z-w)^2

public lemma mask_analytic (A₀ : Finset ℂ) (z : ℂ) : AnalyticAt ℂ (mask A₀) z :=
  Finset.analyticAt_fun_prod (f:=fun w z : ℂ ↦ (z-w)^2) A₀
    (fun _ _ ↦ (analyticAt_id.sub analyticAt_const).pow _)

/-- The principal parts have order at most two. This property is independent
of the values assigned at the poles themselves. -/
@[expose] public def Clears (A₀ : Finset ℂ) (S : Set ℂ) (F : ℂ → ℂ) :=
  ∃ H, AnalyticOnNhd ℂ H S ∧ ∀ z ∈ S, z ∉ A₀ → H z = mask A₀ z * F z

public theorem Clears.pair (h : x ∈ S → x ∈ A₀) (a b : ℂ) :
    Clears A₀ S (Moment.pair a b x) := by
  by_cases p : x ∈ S
  · refine ⟨fun z ↦ mask (A₀.erase x) z * (a+b*(z-x)),fun z _ ↦
      (mask_analytic _ _).mul (analyticAt_const.add
        (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))),?_⟩
    intro z _ j
    have u : z-x ≠ 0 := sub_ne_zero.mpr (fun e ↦ j (e.symm ▸ h p))
    unfold mask
    rw [← Finset.prod_erase_mul A₀ (fun w ↦ (z-w)^2) (h p),Moment.pair]
    field_simp
  refine ⟨fun z ↦ mask A₀ z * Moment.pair a b x z,?_,fun _ _ _ ↦ rfl⟩
  intro z j
  have u : z-x ≠ 0 := sub_ne_zero.mpr (fun e ↦ p (e ▸ j))
  have d : AnalyticAt ℂ (fun z ↦ z-x) z := analyticAt_id.sub analyticAt_const
  exact (mask_analytic _ _).mul ((analyticAt_const.div (d.pow _) (pow_ne_zero _ u)).add
    (analyticAt_const.div d u))

public lemma Clears.add (f : Clears A₀ S F) (g : Clears A₀ S G) :
    Clears A₀ S (fun z ↦ F z + G z) := by
  obtain ⟨H,a,h⟩ := f
  obtain ⟨J,b,j⟩ := g
  refine ⟨fun z ↦ H z + J z,fun z m ↦ (a z m).add (b z m),?_⟩
  intro z m e
  dsimp only
  rw [h z m e,j z m e,mul_add]

public lemma Clears.sub (f : Clears A₀ S F) (g : Clears A₀ S G) :
    Clears A₀ S (fun z ↦ F z - G z) := by
  obtain ⟨H,a,h⟩ := f
  obtain ⟨J,b,j⟩ := g
  refine ⟨fun z ↦ H z - J z,fun z m ↦ (a z m).sub (b z m),?_⟩
  intro z m e
  dsimp only
  rw [h z m e,j z m e,mul_sub]

public lemma Clears.scalar (f : Clears A₀ S F) (a : ℂ) :
    Clears A₀ S (fun z ↦ a*F z) := by
  obtain ⟨H,d,h⟩ := f
  refine ⟨fun z ↦ a*H z,fun z m ↦ analyticAt_const.mul (d z m),?_⟩
  intro z m e
  dsimp only
  rw [h z m e,mul_left_comm]

public lemma Clears.sum {I : Finset ℕ} {Y : ℕ → ℂ → ℂ}
    (f : ∀ i ∈ I, Clears A₀ S (Y i)) :
    Clears A₀ S (fun z ↦ ∑ i ∈ I, Y i z) := by
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨fun _ ↦ 0,fun _ _ ↦ analyticAt_const,fun _ _ _ ↦ by simp⟩
  | @insert i I h ih =>
    simp only [Finset.sum_insert h]
    exact (f i (Finset.mem_insert_self ..)).add
      (ih fun j m ↦ f j (Finset.mem_insert_of_mem m))

end Polar

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

module

public import MandelbrotArea.RimReturnPlaneSeparatorMarkedDisk
public import MandelbrotArea.RimReturnPlaneSeparatorTraceNear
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
# Matching one period to each weak visit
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
open Gap.Rotor Sweep.NearlyNeutral
namespace WeakReturn
variable {Q h j₀ : ℕ} {W₁ : ι → ℂ} {κ₁ : ℝ}

open Extension
variable {y₀ : ℕ × ℂ} {y₁ : ι → ℕ × ℂ}

/-- A common periodic point and period at each index. The bounds on
the radius and on the two orbit scales are independent of the demanded
accuracy. The period becomes short relative to the time of the visit. A nearby visit can supply
the small derivative. -/
public structure Matching (l : Filter ι) (c : ℂ) (κ₀ I₀ : ι → ℕ)
    (y₁ : ι → ℕ × ℂ) (B T α κ₁ : ℝ) (m : ℕ) : Prop where
  infinite : InfiniteReturns c
  fence : 1 ≤ B
  width : 1 ≤ T
  positive : 0 < α
  upper : α ≤ 1
  level : 0 < m
  late : Tendsto κ₀ l atTop
  base : ∀ᶠ v in l, Shielded c (κ₀ v) B ∧ Base c (κ₀ v) (α*‖critical (κ₀ v) c‖) ∧
    I₀ v ≤ κ₀ v ∧ ‖critical (I₀ v) c‖ ≤ T*‖critical (κ₀ v) c‖ ∧
    Sweep.NearlyNeutral.Marked c (κ₀ v) (α*‖critical (κ₀ v) c‖) ((T/α)^2) κ₁ m (y₁ v)
  visits : ∀ ε : ℝ, 0 < ε → ∀ u : ℕ, ∀ᶠ v in l,
    NearWeak c (κ₀ v) (I₀ v) ε ∧ Sweep.NearlyNeutral.Match c (κ₀ v) u
      (α*‖critical (κ₀ v) c‖) κ₁ 1 ε (I₀ v) (y₁ v)

namespace Matching
variable (hw : Matching l c κ₀ I₀ y₁ B T α κ₁ m)
include hw

public lemma height : 1 ≤ T/α := (one_le_div hw.positive).mpr (hw.upper.trans hw.width)

public lemma radius : 0 < 1/(2*(m:ℝ)) ∧ 1/(2*(m:ℝ)) ≤ 1 := by
  have P : (1:ℝ) ≤ m := by exact_mod_cast hw.level
  have r : (0:ℝ) < m := by linarith only [P]
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith only [P])⟩

public theorem local_turn :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ v in l,
      Turn c (y₁ v).2 (y₁ v).1 (d*(α*‖critical (κ₀ v) c‖)^2) := by
  obtain ⟨r,h⟩ := hw.radius
  refine ⟨(1/(2*(m:ℝ)))^2/80,by positivity,?_⟩
  filter_upwards [hw.base,hw.visits 1 one_pos 1] with v E V
  exact marked_turn r h E.2.1.pos (marked_disk E.2.2.2.2 hw.level)
    V.2.2.2.2.1 le_rfl

public lemma positive_period : ∀ᶠ v in l, 0 < (y₁ v).1 :=
  (hw.visits 1 one_pos 1).mono fun _ h ↦ h.2.2.2.2.1.pos

public lemma early (n : ℕ) : ∀ᶠ v in l, n*(y₁ v).1 ≤ I₀ v+1 :=
  (hw.visits 1 one_pos n).mono fun _ h ↦ h.2.2.2.1

public lemma location {u : ℕ} (v : ι)
    (b : Base c (κ₀ v) (α*‖critical (κ₀ v) c‖))
    (h : I₀ v ≤ κ₀ v) (g : ‖critical (I₀ v) c‖ ≤ T*‖critical (κ₀ v) c‖)
    (e : Sweep.NearlyNeutral.Match c (κ₀ v) u (α*‖critical (κ₀ v) c‖) κ₁ 1
      (1/2) (I₀ v) (y₁ v)) :
    (α*‖critical (κ₀ v) c‖)^2/4 ≤ dist (y₁ v).2 c ∧
    dist (y₁ v).2 c ≤ ((T/α)^2 + 1)*(α*‖critical (κ₀ v) c‖)^2 := by
  have J := e.2.2.2.2.1
  have a := hw.positive
  have p := b.pos
  have t := pow_le_pow_left₀ p.le (b.earlier _ h) 2
  have r := pow_le_pow_left₀ (norm_nonneg _) g 2
  rw [add_mul,one_mul,← mul_pow,show T/α*(α*‖critical (κ₀ v) c‖) = T*‖critical (κ₀ v) c‖ by field_simp]
  have V := dist_triangle (critical (I₀ v+1) c) (y₁ v).2 c
  have W := dist_triangle (y₁ v).2 (critical (I₀ v+1) c) c
  rw [dist_comm (critical (I₀ v+1) c) (y₁ v).2] at V
  constructor <;> linarith only [J,t,r,V,W,square_distance c (I₀ v),
    sq_nonneg (α*‖critical (κ₀ v) c‖)]

end Matching

end WeakReturn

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

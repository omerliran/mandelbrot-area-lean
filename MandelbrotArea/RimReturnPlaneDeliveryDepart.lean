module

public import MandelbrotArea.RimReturnPlaneDeliveryTrack
public import MandelbrotArea.RimReturnPlaneDuoAnnulus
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
# A fixed tube through the departing position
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
namespace Delivery
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

open Duo

/-- The first sampled iterate outside a prescribed disk about the
first position (zero if this never occurs). -/
@[expose] public def firstOut (c : ℂ) (k i j : ℕ) (d : ℝ) :=
  if H : ∃ m : ℕ, d < dist (Moment.point c k (i+m*(j-i))) (Moment.point c k i)
  then Nat.find H else 0

public theorem firstOut.eq (f : d < dist (Moment.point c k (i+m*(j-i))) (Moment.point c k i))
    (h : ∀ w < m, dist (Moment.point c k (i+w*(j-i))) (Moment.point c k i) ≤ d) :
    firstOut c k i j d = m := by
  have H := Exists.intro (p:=fun w : ℕ ↦ d <
    dist (Moment.point c k (i+w*(j-i))) (Moment.point c k i)) m f
  rw [firstOut,dite_eq_left H]
  exact le_antisymm (Nat.find_min' H f) (le_of_not_gt fun w ↦ (h _ w).not_gt (Nat.find_spec H))

/-- With fixed source size and target radius, first departure eventually
occurs after any prescribed number of blocks. Every phase up through
departure lies in the same tube, and the departing position lies
inside the target radius but a fixed positive distance from the center. -/
public theorem depart (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (a : 0 < α) (u : 0 < ρ) :
    ∃ d : ℝ, 0 < d ∧ ∀ N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ {c : ℂ} {k i j : ℕ},
      InfiniteReturns c → Shielded c k B → Revisit c k i j T η ε →
      let m := firstOut c k i j d
      N < m ∧ d < dist (Moment.point c k (i+m*(j-i))) (Moment.point c k i) ∧
      dist (Moment.point c k (i+m*(j-i))) (Moment.point c k i) ≤ ρ ∧
      ∀ n ≤ i+m*(j-i), Moment.point c k n ∈ tube c k j α := by
  obtain ⟨A,y,F⟩ := FlightWindow.source b
  have U := one_pos.trans_le t
  have A₀ := one_pos.trans_le y
  let ν := min (1/16) (min (α*A) (ρ/(16*T)))
  have p : 0 < ν := by unfold ν;positivity
  have v : 16*ν ≤ 1 := by linarith only [show ν ≤ 1/16 from min_le_left _ _]
  have l : ν ≤ α*A := (min_le_right _ _).trans (min_le_left _ _)
  have q : ν ≤ ρ/(16*T) := (min_le_right _ _).trans (min_le_right _ _)
  let d := ν*η/(16*T*A)
  have h : 0 < d := by unfold d; positivity
  have D : d ≤ η/(256*T*A) := by
    unfold d
    field_simp
    linarith only [v]
  have r : d ≤ η/(16*T*A) := div_le_div_of_nonneg_right
    (mul_le_of_le_one_left e.le (by linarith only [v])) (by positivity)
  let L := 1+8*T/d
  have P : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have V := one_pos.trans_le P
  refine ⟨d,h,fun N ↦ ?_⟩
  let ε := min (ρ/2) (d/(16*L^N))
  have o : 0 < ε := by unfold ε; positivity
  refine ⟨ε,o,?_⟩
  intro c k i j s w z
  have Ω := F s w (norm_nonneg _)
  obtain ⟨m,H,J,K⟩ := Revisit.annulus Ω t e z h D
  rw [firstOut.eq J H]
  refine ⟨?_,J,K.trans ?_,fun n n₀ ↦ track Ω t p v l z H n₀⟩
  · by_contra! r₀
    have Y : ε ≤ d/(16*L^N) := min_le_right _ _
    rw [le_div_iff₀ (by positivity),mul_comm ε,mul_assoc] at Y
    have X : 16*(L^m*ε) ≤ d := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ P r₀) o.le) (by norm_num : (0:ℝ) ≤ 16)).trans Y
    exact J.not_ge ((Revisit.repeat_gap Ω t h r z o X).trans (by linarith only [X,h]))
  · have M : 128*T^2*A/η*d = 8*ν*T := by unfold d;field_simp;ring
    rw [M]
    linarith only [(le_div_iff₀ (by positivity : 0 < 16*T)).mp q,
      show ε ≤ ρ/2 from min_le_left _ _]

end Delivery

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

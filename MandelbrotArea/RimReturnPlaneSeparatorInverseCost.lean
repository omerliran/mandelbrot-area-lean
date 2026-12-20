module

public import MandelbrotArea.RimReturnPlaneSeparatorProtect
public import MandelbrotArea.RimReturnGapExtendSpacing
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
# An obstruction requires a weak visit within the time gap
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

public lemma blocked_orbit (h : Base c k L) (p : 0 < R)
    (a : i ≤ k+1) (e : m < i)
    (t : ¬ Backward.Inverse c (critical i c) (critical m c) (i-m) R) :
    ∃ j < i-m, dist (critical j c) (critical i c) < R ∧
      L^2*‖dyn c j‖ < 64*R := by
  have r := h.pos
  by_contra! u
  have Z : ∀ j ≤ i-m, Backward.Inverse c (critical i c) (critical (i-j) c) j R := by
    intro j
    induction j with
    | zero =>
      intro _
      exact Backward.trivial_inverse _ p
    | succ j ih =>
      intro l
      obtain ⟨g,q,w⟩ := ih (by omega)
      apply Backward.advance q
      · rw [w,show i-j=i-(j+1)+1 by omega]
        rfl
      intro v
      have V : L^2/8 ≤ dist (g 0) c := by
        rw [w,show i-j=i-j-1+1 by omega,square_distance]
        have A := pow_le_pow_left₀ r.le (h.earlier (i-j-1) (by omega)) 2
        linarith only [A,sq_nonneg L]
      have I := h.clear.injective (show j ≤ k by omega)
      obtain ⟨H,U⟩ := Rescaling.crossing q v (show 0 < L^2/8 by positivity)
        (I.mono (ball_subset_ball (by linarith only [sq_nonneg L]))) V
      linarith only [u j (by omega) H,U]
  apply t
  simpa only [Nat.sub_sub_self e.le] using Z (i-m) le_rfl

/-- Failure to pull a disk of radius d times the scale all the way
back forces a weak visit earlier than the time gap. -/
public theorem inverse_cost (b : 1 ≤ B) (t : 1 ≤ T) (z : 0 < θ) :
    ∃ d : ℝ, 0 < d ∧ ∀ {c : ℂ} {k i j : ℕ}, InfiniteReturns c → Shielded c k B →
      i < j → j ≤ k+1 → ‖critical j c‖ ≤ T*‖critical k c‖ →
      (∀ m < j-i, ‖critical m c‖ ≤ (T+1)*‖critical k c‖ → θ ≤ ‖dyn c (m+1)‖) →
      Backward.Inverse c (critical j c) (critical i c) (j-i) (d*‖critical k c‖) := by
  obtain ⟨α,o,a,F⟩ := Extension.base b
  have u := one_pos.trans_le t
  let d := min 1 (θ*α^2/(128*(T+1)))
  have p : 0 < d := by unfold d;positivity
  have l : d ≤ 1 := min_le_left ..
  have v : d*(128*(T+1)) ≤ θ*α^2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨d,p,?_⟩
  intro c k i j s y J K₀ W H
  have R := norm_pos_iff.mpr (s.no_center k)
  by_contra h
  obtain ⟨m,M₀,D,U⟩ := blocked_orbit (F s.exceptional_mem.2 y) (mul_pos p R) K₀ J h
  rw [dist_eq_norm] at D
  have X : ‖critical m c‖ ≤ (T+1)*‖critical k c‖ := by
    linarith only [D,W,norm_sub_norm_le (critical m c) (critical j c),
      mul_le_mul_of_nonneg_right l R.le]
  have L := H _ M₀ X
  rw [critical_step] at L
  apply (mul_lt_mul_of_pos_left U (show 0 < 2*(T+1) by positivity)).not_ge
  linarith only [mul_le_mul_of_nonneg_right v R.le,
    mul_le_mul_of_nonneg_right L (show 0 ≤ α^2*‖critical k c‖ by positivity),
    mul_le_mul_of_nonneg_right X
      (show 0 ≤ 2*α^2*‖critical k c‖*‖dyn c m‖ by positivity)]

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

module

public import MandelbrotArea.RimReturnPlaneMotionUniversal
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
# Nearby preimages on a uniform parameter disk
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
open Punctures.Contacts
variable {I₀ J₁ : ι → ℕ}

public lemma relative_iterate (u : critical i a ≠ 0) (j m : ℕ) (z : ℂ) :
    (relativeMap a i j)^[m] (z / critical i a) =
      (quad a)^[m*(j-i)] z / critical i a := by
  induction m with
  | zero => simp
  | succ m h =>
    rw [iterate_succ_apply',h,relativeMap,mul_div_cancel₀ _ u,
      Nat.succ_mul,add_comm (m*(j-i)),iterate_add_apply]

/-- One eighth of the nearest-center disk works for every accuracy.
The number of passes depends on the accuracy and is fixed before
taking the limit along the ultrafilter. -/
public theorem mobile_zeros (L : Ultrafilter ι) (s : InfiniteReturns c) (f : ¬Ample c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε) (p : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ v in (L:Filter ι),
      ∀ a ∈ closedBall c (proximity c (κ₀ v)/8),
        ∃ z ∈ closedBall (1:ℂ) ε, (relativeMap a (I₀ v) (J₁ v))^[m] z = 0 := by
  obtain ⟨d,q,H⟩ := near_pull s f b₀ t e w p
  obtain ⟨m,K,h,k,F⟩ := tame_all L s b₀ t e w q
  have G := retain_distance L s b₀ t e w f m (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine ⟨m,h,?_⟩
  filter_upwards [w _ one_pos,H m (T+d) K (by linarith only [t,q]) k,F,G] with v g V U B₁
  obtain ⟨z,X,Y,W⟩ := U
  let n := m*(J₁ v-I₀ v)
  have n₀ : 0 < n := Nat.mul_pos h (Nat.sub_pos_of_lt g.2.first)
  have r := proximity_pos s.exceptional_mem.2 (κ₀ v)
  have a₀ := g.2.last
  have P := B₁ n ((Nat.mul_le_mul_left m (show J₁ v-I₀ v ≤ κ₀ v+1-I₀ v by omega)).trans
    (Nat.le_add_left ..))
  let R := (1:ℝ)/2*proximity c (κ₀ v)
  have D : 0 < R := by unfold R; positivity
  have C : Schottky.clear c R (κ₀ v+1) :=
    fun a o ↦ gap_clear _ _ _ (ball_subset_ball (by unfold R; linarith only [r]) o)
  have J : Schottky.clear c R (n+1) := fun a o ↦ gap_clear _ _ _ (ball_subset_ball P o)
  obtain ⟨Z,O,E⟩ := Punctures.extend J (mem_ball_self D) (Nat.le_succ n) X
  rw [(state c z _).2.deriv] at W
  have t₁ := g.2.bounded
  rw [Moment.point,norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.no_center _))] at t₁
  have T₀ : ‖z‖ ≤ (T+d)*‖critical (κ₀ v) c‖ := by
    rw [dist_eq_norm] at Y
    linarith only [norm_le_norm_sub_add z (critical (I₀ v) c),t₁,Y]
  rw [← E] at T₀ W Y
  have A := V D C n₀ (Nat.le_add_left ..) O T₀ W Y
  intro a x
  have y : a ∈ closedBall c (R/4) := by rwa [show R/4 = proximity c (κ₀ v)/8 by unfold R; ring]
  have b := closedBall_subset_ball (by linarith only [D] : R/4 < R) y
  have l := C a b _ (Nat.lt_succ_of_le (g.2.first.le.trans g.2.last))
  refine ⟨_,mem_closedBall.mpr (A _ y),?_⟩
  rw [relative_iterate l,O.ends _ b,zero_div]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

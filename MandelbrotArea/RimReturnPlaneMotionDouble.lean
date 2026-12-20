module

public import MandelbrotArea.RimReturnPlaneMotionControl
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
# Two close positions on a precritical orbit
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

/-- There are precritical points of fixed lag depth with controlled
derivative, close to the first visit both at the start and after
one lag. -/
public theorem nearby_hits (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (u : 0 < θ) :
    ∃ m : ℕ, ∃ K : ℝ, 0 < m ∧ 0 < K ∧ ∀ᶠ v in (L:Filter ι), ∃ z : ℂ,
      (quad c)^[m*(J₁ v-I₀ v)] z = 0 ∧
      ‖mulAt c z (m*(J₁ v-I₀ v))‖ ≤ K ∧
      dist z (critical (I₀ v) c) ≤ θ*‖critical (κ₀ v) c‖ ∧
      dist ((quad c)^[J₁ v-I₀ v] z) (critical (I₀ v) c) ≤ θ*‖critical (κ₀ v) c‖ := by
  obtain ⟨R,M,r,a,H⟩ := step_control s b₀ t e w
  have p := one_pos.trans_le a
  let d := min R (θ/(M+1))
  have q : 0 < d := by unfold d; positivity
  have y : (M+1)*d ≤ θ := (le_div_iff₀' (by positivity)).mp (min_le_right ..)
  have l : d ≤ θ := by linarith only [y,mul_pos p q]
  obtain ⟨m,K,x,b,F⟩ := tame_all L s b₀ t e w q
  refine ⟨m,K,x,b,?_⟩
  filter_upwards [F,H _ q] with v V W
  obtain ⟨z,j,g,k⟩ := V
  rw [(state c z _).2.deriv] at k
  have Z := norm_nonneg (critical (κ₀ v) c)
  refine ⟨z,j,k,g.trans (mul_le_mul_of_nonneg_right l Z),?_⟩
  apply (W.move _ (g.trans (mul_le_mul_of_nonneg_right (min_le_left ..) Z))).trans
  linarith only [mul_le_mul_of_nonneg_left g p.le,mul_le_mul_of_nonneg_right y Z]

public lemma small_hit {q : ℕ} (h : LocalStep c i q ‖critical k c‖ R M ε)
    (t : ‖critical i c‖ ≤ T*‖critical k c‖) (p : 0 < K)
    (l : dist z (critical i c) ≤ R*‖critical k c‖)
    (j : dist ((quad c)^[q] z) (critical i c) ≤ R*‖critical k c‖)
    (g : ‖mulAt c z ((m+1)*q)‖ ≤ K) :
    Run c k q 1 (m*q) (T+R) (16*K) z := by
  have J (x : ℂ) (v : dist x (critical i c) ≤ R*‖critical k c‖) :
      ‖x‖ ≤ (T+R)*‖critical k c‖ := by
    rw [dist_eq_norm] at v
    linarith only [v,t,norm_le_norm_sub_add x (critical i c)]
  rw [Nat.add_mul,one_mul,Nat.add_comm] at g
  intro n a
  interval_cases n
  · simpa only [Nat.sub_zero,one_mul,zero_mul,iterate_zero_apply] using
      And.intro (J z l) (g.trans (show K ≤ 16*K by linarith only [p]))
  simpa only [Nat.sub_self,zero_mul,zero_add,one_mul] using
    And.intro (J _ j) (h.suffix l g)

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

module

public import MandelbrotArea.RimReturnPlaneMotionDouble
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
# A common parameter disk for sublinear lags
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

/-- Sublinear lags need no separation of limiting phase points.
Every fixed number of lags fits inside the original clear prefix. -/
public theorem short_approach (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (y : ∀ m : ℕ, ∀ᶠ v in (L:Filter ι), m*(J₁ v-I₀ v) ≤ κ₀ v) :
    Approach (L:Filter ι) c κ₀ I₀ J₁ 1 := by
  intro ε p
  obtain ⟨A,a,F⟩ := FlightWindow.source b₀
  obtain ⟨R,M,r,_,H⟩ := step_control s b₀ t e w
  have P := one_pos.trans_le a
  let d := min (min ε R) (1/(2*A))
  have D : 0 < d := by unfold d; positivity
  have Q : d ≤ ε := (min_le_left ..).trans (min_le_left ..)
  have U : d ≤ R := (min_le_left ..).trans (min_le_right ..)
  have B₁ : d*(2*A) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  obtain ⟨m,K,m₀,q,G⟩ := nearby_hits L s b₀ t e w D
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero m₀.ne'
  refine ⟨0,0,T+R,16*K,by linarith only [r,t],by positivity,?_⟩
  filter_upwards [G,H _ one_pos,y m,w _ one_pos] with v X W j g
  obtain ⟨z,h,u,o,l⟩ := X
  have Ω := F s g.1 (norm_nonneg _)
  have a₀ := Ω.earlier _ (g.2.first.le.trans g.2.last)
  rw [Ω.final] at a₀
  have Y := norm_pos_iff.mpr (s.no_center (κ₀ v))
  have N : 0 < m := by
    by_contra! Z
    rw [Nat.eq_zero_of_le_zero Z,Nat.succ_eq_add_one,zero_add,one_mul] at h
    rw [h,dist_zero_left] at l
    linarith only [a₀,mul_le_mul_of_nonneg_left l P.le,mul_le_mul_of_nonneg_right B₁ Y.le,Y]
  let q₀ := J₁ v-I₀ v
  have E : (quad c)^[m*q₀] ((quad c)^[q₀] z) = 0 := by
    rw [← iterate_add_apply,← Nat.succ_mul]
    exact h
  obtain ⟨Z,V,Zc⟩ := Punctures.extend (gap_clear c (κ₀ v))
    (mem_ball_self (proximity_pos s.exceptional_mem.2 _)) (Nat.le_succ_of_le j) E
  have L₀ := g.2.bounded
  rw [Moment.point,norm_div,div_le_iff₀ Y] at L₀
  have C := mul_le_mul_of_nonneg_right U Y.le
  have B₂ := mul_le_mul_of_nonneg_right Q Y.le
  rw [one_mul,zero_mul,Nat.add_zero,zero_add,one_mul]
  exact ⟨_,z,Z,Nat.mul_pos N (Nat.sub_pos_of_lt g.2.first),j,V,
    small_hit W L₀ q (o.trans C) (l.trans C) u,Zc.symm,o.trans B₂,l.trans B₂⟩

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

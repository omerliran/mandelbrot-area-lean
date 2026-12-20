module

public import MandelbrotArea.RimReturnPlaneMotionReplace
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
# One parameter radius for all the redirected orbits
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

/-- Choose one endpoint first, continue it on a fixed disk, and
redirect every other segment to this endpoint. -/
public theorem common_approach (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (p : 0 < r) (a : 1 ≤ M) (o : (M+2)*r ≤ R)
    (f : ∀ᶠ v in (L:Filter ι), ∀ n ≤ κ₀ v,
      dist (Moment.point c (κ₀ v) n) (Moment.point c (κ₀ v) (I₀ v)) ≤ r/2 ∨
        (M+2)*r < dist (Moment.point c (κ₀ v) n) (Moment.point c (κ₀ v) (I₀ v)))
    (H : ∀ᶠ v in (L:Filter ι),
      LocalStep c (I₀ v) (J₁ v-I₀ v) ‖critical (κ₀ v) c‖ R M r)
    (G : ∀ θ : ℝ, 0 < θ → Exits (L:Filter ι) c κ₀ I₀ J₁ r M θ (ball x (r/128))) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ Approach (L:Filter ι) c κ₀ I₀ J₁ d := by
  obtain ⟨_,m,K,k,F⟩ := G 1 one_pos
  obtain ⟨d,D,q,P⟩ := parameter_lags b₀ t e m
  have M₁ := one_pos.trans_le a
  have R₁ : 0 < R := lt_of_lt_of_le (by positivity) o
  refine ⟨d,D,q,?_⟩
  intro ε u
  let θ := min (ε/2) (r/2)
  have J : 0 < θ := lt_min (half_pos u) (half_pos p)
  have W : θ < r := lt_of_le_of_lt (min_le_right ..) (half_lt_self p)
  have Q : 2*θ ≤ ε := (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mp (min_le_left ..)
  obtain ⟨n,_,_,_,V⟩ := G _ J
  refine ⟨n,m,T+R,K*M^(n+1),by linarith only [t,R₁],by positivity,?_⟩
  filter_upwards [w _ D,H,V,F,exit_clear s b₀ t e w p a f (n+1),
    mark_stays s b₀ t e w (half_pos p) (n+1)] with v g b X Y U A
  obtain ⟨z,y,C,E,_⟩ := X
  obtain ⟨_,y₁,_,B₁,h,h₀,h₁,B₂,B₃⟩ := Y
  have y₀ := proximity_pos s.exceptional_mem.2 (κ₀ v)
  have i := P s g.1 g.2 le_rfl y₀ (gap_clear c (κ₀ v))
  have h₂ := h₁.trans (Nat.le_add_left _ (κ₀ v))
  obtain ⟨Z,L₀,Zc⟩ := Punctures.extend i (mem_ball_self (mul_pos D y₀))
    (Nat.le_succ_of_le h₂) B₂
  have T₀ := norm_pos_iff.mpr (s.no_center (κ₀ v))
  have z₀ := g.2.bounded
  rw [Moment.point,norm_div,div_le_iff₀ T₀] at z₀
  have J₀ : dist (y₁/critical (κ₀ v) c) (y/critical (κ₀ v) c) < r/64 := by
    apply lt_of_le_of_lt (dist_triangle _ x _)
    rw [dist_comm x]
    linarith only [mem_ball.mp B₁,mem_ball.mp E]
  obtain ⟨z₁,O₁,O₂,O₃,O₄⟩ := replace_endpoint s C p (Nat.sub_pos_of_lt g.2.first)
    W a o z₀ k b A (U _ C.exit C.outer) J₀ B₃
  have r₀ := mul_le_mul_of_nonneg_right Q T₀.le
  exact ⟨h,z₁,Z,h₀,h₂,L₀,O₁,O₂.trans Zc.symm,O₃.trans r₀,O₄.trans r₀⟩

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

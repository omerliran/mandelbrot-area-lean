module

public import MandelbrotArea.RimReturnPlaneMotionQuiet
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
# Preservation of a complete annulus for all fixed lag counts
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

/-- A uniform disk avoiding earlier critical values about each
exit position through any fixed number of lags. -/
public theorem exit_clear (s : InfiniteReturns c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in l, Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (p : 0 < r) (m₀ : 1 ≤ M)
    (f : ∀ᶠ v in l, ∀ n ≤ κ₀ v,
      dist (Moment.point c (κ₀ v) n) (Moment.point c (κ₀ v) (I₀ v)) ≤ r/2 ∨
        (M+2)*r < dist (Moment.point c (κ₀ v) n) (Moment.point c (κ₀ v) (I₀ v)))
    (m : ℕ) :
    ∀ᶠ v in l, ∀ y : ℂ, r*‖critical (κ₀ v) c‖ ≤ dist y (critical (I₀ v) c) →
      dist y (critical (I₀ v) c) ≤ (M+1)*r*‖critical (κ₀ v) c‖ →
      ∀ n < m*(J₁ v-I₀ v), r/4*‖critical (κ₀ v) c‖ ≤ dist (critical n c) y := by
  obtain ⟨L,a,H⟩ := horizon b₀ t e
  have q := zero_lt_one.trans a
  have j := one_pos.trans_le m₀
  have o := one_pos.trans_le t
  let U := T+(M+2)*r
  have z : 0 < U := by unfold U; positivity
  let α := r/(4*U)
  have A : 0 < α := by unfold α; positivity
  have B₁ : α*U = r/4 := by unfold α; field_simp
  have Q : α ≤ 1 := by
    unfold α
    rw [div_le_one (by positivity)]
    unfold U
    linarith only [p,o,mul_pos j p]
  let ε := α/L^(m+1)
  have E : 0 < ε := by unfold ε; positivity
  have F : L^(m+1)*ε = α := mul_div_cancel₀ _ (by positivity)
  filter_upwards [w _ E,f] with v g X y Y V n h
  have P := norm_pos_iff.mpr (s.no_center (κ₀ v))
  have k := g.2.last
  have G : n ≤ κ₀ v + m*(κ₀ v+1-I₀ v) :=
    h.le.trans ((Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_add_left ..))
  obtain ⟨i,u,Z⟩ := H s g.1 g.2 E (F.trans_le Q) G
  rw [F] at Z
  let x := Moment.point c (κ₀ v) (I₀ v)
  let b := y / critical (κ₀ v) c
  let w := Moment.point c (κ₀ v) n
  let d := Moment.point c (κ₀ v) i
  have R : r ≤ dist b x := by
    unfold b x
    rwa [Moment.point,scale_dist,le_div_iff₀ P]
  have S : dist b x ≤ (M+1)*r := by
    unfold b x
    rwa [Moment.point,scale_dist,div_le_iff₀ P]
  suffices h₀ : r/4 ≤ dist w b by
    unfold w b at h₀
    rwa [Moment.point,scale_dist,le_div_iff₀ P] at h₀
  by_contra! N
  have O : ‖w‖ ≤ U := by
    have D := dist_triangle w x 0
    rw [dist_zero_right,dist_zero_right] at D
    have Y₀ : ‖x‖ ≤ T := g.2.bounded
    unfold U
    linarith only [D,N,S,dist_triangle w b x,p,Y₀]
  have I : dist w d ≤ r/4 :=
    Z.trans ((mul_le_mul_of_nonneg_left O A.le).trans_eq B₁)
  have W : dist d x ≤ r/2 ∨ (M+2)*r < dist d x := X i u
  rcases W with W|W
  · linarith only [W,R,dist_triangle b w x,dist_triangle w d x,I,N,dist_comm b w]
  linarith only [p,W,S,dist_triangle d w x,dist_triangle w b x,I,N,dist_comm d w]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

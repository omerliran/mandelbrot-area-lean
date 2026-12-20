module

public import MandelbrotArea.RimReturnPlaneMotionFlat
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
# Logarithmic velocities at an expanding revisit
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

public lemma relative_velocity (s : InfiniteReturns c) (k i j : ℕ) :
    deriv (relativeVisit c k i j) 0 / relativeVisit c k i j 0 =
      (proximity c k:ℂ) * (velocity c j - velocity c i) := by
  have h : HasDerivAt (atScale c k) (proximity c k:ℂ) 0 := by
    have h := ((hasDerivAt_id' (0:ℂ)).const_mul (proximity c k:ℂ)).const_add c
    rw [mul_one] at h
    exact h
  have u : atScale c k 0 = c := by simp [atScale]
  have e : critical i (atScale c k 0) ≠ 0 := u.symm ▸ s.no_center i
  have v := ((critical_entire j _).hasDerivAt.comp 0 h).div
    ((critical_entire i _).hasDerivAt.comp 0 h) e
  have E : deriv (relativeVisit c k i j) 0 =
      (deriv (critical j) (atScale c k 0)*(proximity c k:ℂ)*critical i (atScale c k 0) -
        critical j (atScale c k 0)*(deriv (critical i) (atScale c k 0)*(proximity c k:ℂ))) /
        (critical i (atScale c k 0))^2 := v.deriv
  rw [E,relativeVisit,u,velocity,velocity]
  have p := s.no_center i
  have q := s.no_center j
  field_simp

/-- Convergence on the full disk controls the first derivatives. -/
public lemma flat_derivative (s : InfiniteReturns c)
    (w : ∀ᶠ v in l, I₀ v ≤ κ₀ v)
    (h : TendstoLocallyUniformlyOn (fun v ↦ relativeVisit c (κ₀ v) (I₀ v) (J₁ v))
      (fun _ ↦ 1) l (ball 0 1)) :
    Tendsto (fun v ↦ proximity c (κ₀ v) * ‖velocity c (J₁ v) - velocity c (I₀ v)‖)
      l (𝓝 0) := by
  have X := mem_ball_self (x:=(0:ℂ)) one_pos
  have D := h.deriv (w.mono fun _ y ↦
    (relative_analytic s y _).differentiableOn) isOpen_ball
  have Z := ((D.tendsto_at X).div (h.tendsto_at X) (by exact one_ne_zero)).norm
  simp only [deriv_const',zero_div,norm_zero] at Z
  apply Z.congr'
  filter_upwards with i
  change ‖deriv (relativeVisit c (κ₀ i) (I₀ i) (J₁ i)) 0 /
      relativeVisit c (κ₀ i) (I₀ i) (J₁ i) 0‖ = _
  rw [relative_velocity s,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (proximity_pos s.exceptional_mem.2 _).le]

/-- The difference of logarithmic velocities is negligible on the
parameter scale if an expanding revisit does not give coverage. -/
public theorem velocity_flat (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < δ)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (a : ∀ᶠ v in (L:Filter ι),
      1+2*δ ≤ ‖deriv ((quad c)^[J₁ v-I₀ v]) (critical (I₀ v) c)‖)
    (f : ¬Ample c) :
    Tendsto (fun v ↦ proximity c (κ₀ v) * ‖velocity c (J₁ v) - velocity c (I₀ v)‖)
      (L:Filter ι) (𝓝 0) := by
  have h := expanding_flat L s b₀ t e p w a f
  exact flat_derivative s ((w 1 one_pos).mono fun _ y ↦ y.2.first.le.trans y.2.last) h

public theorem velocity_coverage (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < δ)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (a : ∀ᶠ v in (L:Filter ι),
      1+2*δ ≤ ‖deriv ((quad c)^[J₁ v-I₀ v]) (critical (I₀ v) c)‖)
    (b : 0 < β₁) (v : ∀ᶠ i in (L:Filter ι),
      β₁ ≤ proximity c (κ₀ i) * ‖velocity c (J₁ i) - velocity c (I₀ i)‖) : Ample c := by
  by_contra f
  exact b.not_ge (ge_of_tendsto (velocity_flat L s b₀ t e p w a f) v)

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

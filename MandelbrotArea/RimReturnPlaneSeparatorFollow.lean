module

public import MandelbrotArea.RimReturnPlaneSeparatorNear
public import MandelbrotArea.RimReturnPlaneMotionDeepZero
public import MandelbrotArea.RimReturnPlaneMotionLongFree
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
# Simultaneous motion near weak returns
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

public lemma comparable (b : 1 ≤ B) (t : 1 ≤ T) (h : Shielded c k B)
    (m₀ : m ≤ k) (z₀ : (quad c)^[m] z = 0) (g : ‖z‖ ≤ T*‖critical k c‖) :
    Ramified.comparable c z m (T*B) := by
  intro j l
  let w := (quad c)^[j] z
  have A : (quad c)^[m-j-1] (quad c w) = 0 := by
    rw [← iterate_succ_apply (quad c) (m-j-1) w,show (m-j-1).succ = m-j by omega]
    unfold w
    rw [← iterate_add_apply,Nat.sub_add_cancel l.le,z₀]
  have Q := h _ (by omega) _ A
  rw [root_distance] at Q
  have U : ‖critical k c‖ ≤ B*‖w‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact Q.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ b (by decide : 2 ≠ 0)) (sq_nonneg _))
  rw [mul_assoc]
  exact g.trans (mul_le_mul_of_nonneg_left U (zero_le_one.trans t))

/-- One analytic motion works for every nearby critical visit.
The tolerance at the center is chosen before the derivative cap. -/
public theorem follow (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (p : 0 < α) (q : α < 1) (u : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {T K : ℝ}, 1 ≤ T → 0 < K →
      ∀ᶠ k : ℕ in atTop, ∀ {m : ℕ} {z : ℂ}, Shielded c k B →
        0 < m → m ≤ k → (quad c)^[m] z = 0 → ‖mulAt c z m‖ ≤ K →
        ‖z‖ ≤ T*‖critical k c‖ →
        ∃ Z, Pull c (proximity c k) m Z ∧ Z c = z ∧
          ∀ i ≤ k, dist z (critical i c) ≤ d*‖critical k c‖ →
            ∀ a ∈ closedBall c (α*proximity c k), dist (Z a / critical i a) 1 ≤ ε := by
  obtain ⟨β₁,x,y⟩ := exists_between q
  obtain ⟨d,d₀,H⟩ := keep_close_core (2*α/(β₁-α)) u
  obtain ⟨A,S,F⟩ := FlightWindow.source b
  have P := one_pos.trans_le S
  refine ⟨d/A,div_pos d₀ P,?_⟩
  intro T K t v
  filter_upwards [long_free s f b t (one_le_mul_of_one_le_of_one_le t b) v (p.trans x) y]
    with k G
  intro m z h m₀ l E M j
  have r := proximity_pos s.exceptional_mem.2 k
  have C := gap_clear c k
  obtain ⟨Z,U,D⟩ := Punctures.extend C (mem_ball_self r) (Nat.le_succ_of_le l) E
  refine ⟨Z,U,D,?_⟩
  have N := comparable b t h l E j
  rw [← D] at j E M N
  have B₁ := G h r C m₀ U ⟨E,N,M⟩ j
  have S₀ := ball_subset_ball (x:=c) (mul_le_of_le_one_left r.le y.le)
  have V : Pull c (β₁*proximity c k) m Z := ⟨U.ana.mono S₀,fun a i ↦ U.ends a (S₀ i)⟩
  intro i I o
  have Ω := F s h (norm_nonneg _)
  have O := Ω.earlier _ I
  rw [Ω.final] at O
  refine H (slice_core s k x) (mul_pos p r).le m₀ V
    (fun a j ↦ C a (S₀ j) _ (Nat.lt_succ_of_le I))
    (fun a j ↦ B₁ _ (ball_subset_closedBall j) _ I) ?_
  rw [D]
  rw [div_mul_eq_mul_div,le_div_iff₀ P] at o
  apply le_of_mul_le_mul_right _ P
  linarith only [o,mul_le_mul_of_nonneg_left O d₀.le]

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

module

public import MandelbrotArea.RimReturnPlaneLagStay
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
# A common stable disk for all fixed powers in the neutral case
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
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
open Continuation Duo
namespace ExpansionGap
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

open Bridge
variable {σ₀ J₁ I₀ : ι → ℕ}

public lemma stable_power (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, Shielded c (κ₀ i) B ∧
      Revisit c (κ₀ i) (ν₀ i) (σ₀ i) T η ε)
    (v : Tendsto (fun i ↦ Moment.point c (κ₀ i) (ν₀ i)) l (𝓝 x))
    (w : ∀ z ∈ closedBall x (2*R), z ≠ x → z ∈ Reach.clear l c κ₀)
    (q : 0 < R) (p : 0 < r) (a : AnalyticAt ℂ G 0) (z : G 0 = 0)
    (H : TendstoLocallyUniformlyOn
      (fun i ↦ Revisit.lagMap c (κ₀ i) (ν₀ i) (σ₀ i)) G l (ball 0 r))
    (y : ‖deriv G 0‖ = 1) (m : ℕ) :
    ∀ᶠ i in l, ∀ z, ‖z‖ < R/8 →
      ‖(Revisit.lagMap c (κ₀ i) (ν₀ i) (σ₀ i))^[m] z‖ ≤ 2*R := by
  by_cases m₀ : m = 0
  · subst m
    exact Eventually.of_forall fun _ _ u ↦ by rw [iterate_zero_apply]; linarith only [q,u]
  have F : Fine l c κ₀ B T η := fun ε p ↦
    (h ε p).mono fun _ j ↦ ⟨j.1,_,_,j.2⟩
  obtain ⟨L,P,X⟩ := Revisit.lag_clear b t e
  let A := L^(m+1)
  let d := η/(8*T*A)
  have U := one_pos.trans P
  have V := one_pos.trans_le t
  have W : 0 < A := by unfold A; positivity
  have S : 0 < d := by unfold d; positivity
  obtain ⟨Y,Z⟩ := endpoint s v p a z H m
  rw [y,one_pow] at Z
  have M := annulus s b t e F w q (by positivity : 0 < d/8) W Y
  have J := Y.sub v
  rw [sub_self] at J
  filter_upwards [h (1/A) (by positivity),M,
    Z.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    Z.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2)),
    J.eventually (closedBall_mem_nhds _ q)] with i u m₁ D E r₀
  have j := u.2
  have C := X (m:=m) s u.1 j (by change A*(1/A) ≤ 1; rw [mul_one_div,div_self W.ne'])
  have I := initial_disk s (j.first.le.trans j.last) W V C j.strong j.bounded
  apply stay s q S I _ D E (Nat.mul_pos (Nat.pos_of_ne_zero m₀) (Nat.sub_pos_of_lt j.first))
  · intro j J
    exact m₁ _ C j (J.le.trans (Nat.le_add_left ..))
  rw [base s]
  exact mem_closedBall_zero_iff.mp r₀

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

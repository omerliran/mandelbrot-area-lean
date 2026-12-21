module

public import MandelbrotArea.RimReturnPlaneFlatControl
public import MandelbrotArea.RimReturnPlaneDuoLag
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
# Weighted flatness at the first two visits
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
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

public lemma Bounds.mono (h : Bounds c k P) (l : P ≤ K) : Bounds c k K := by
  intro n j T t x
  obtain ⟨q,v⟩ := h _ j T t x
  have z := Real.log_nonneg t
  refine ⟨q.trans (mul_le_mul_of_nonneg_right l (by positivity)),?_⟩
  intro θ p e g
  have u := Real.log_nonneg (show 1 ≤ 1/θ by rwa [le_div_iff₀ p,one_mul])
  exact (v θ p e g).trans (mul_le_mul_of_nonneg_right l (by positivity))

public theorem isolated_limit (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < σ)
    (V : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Duo.Pair c (κ₀ v) (I₀ v) (J₁ v) T σ ε) :
    (∃ P : ℝ, 0 < P ∧ ∀ᶠ v in (L:Filter ι), velocity c (I₀ v) ≠ velocity c (J₁ v) ∧
      Bounds c (κ₀ v) (P*‖velocity c (I₀ v) - velocity c (J₁ v)‖)) ∧
    Tendsto (fun v ↦ proximity c (κ₀ v) * ‖velocity c (I₀ v) - velocity c (J₁ v)‖)
      (L:Filter ι) (𝓝 0) := by
  obtain ⟨η,u,D⟩ := floors b t p
  have r := one_pos.trans_le t
  have H (ε : ℝ) (e : 0 < ε) : ∀ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B ∧
      Revisit c (κ₀ i) (I₀ i) (J₁ i) T η ε := by
    filter_upwards [V (ε/T) (by positivity)] with i y
    obtain ⟨W,q⟩ := y
    have J := D s W q.first q.last q.separate q.left q.right q.close
    exact ⟨W,q.first,q.last,J.1,q.left,q.right,by
      rw [dist_comm]
      exact (Duo.Pair.distance s q (by positivity)).trans_eq (div_mul_cancel₀ _ r.ne')⟩
  obtain ⟨d,_,N,y,_,_,F⟩ := first_floor b t p
  have Q : Polar.Law (L:Filter ι) c κ₀ B := by
    apply counted L s h b t u y H (N:=N)
    filter_upwards [V 1 one_pos] with i g
    obtain ⟨W,q⟩ := g
    exact (F s W (q.first.le.trans q.last) q.left (fun n l ↦
      q.separate.2 _ (l.trans q.first) l.ne)).1
  obtain ⟨P,ε,a,e,J⟩ := control_all s b t p Q
  refine ⟨⟨P,a,?_⟩,?_⟩
  · filter_upwards [J,V ε e] with i F q
    exact F q.2
  exact (Revisit.strong_velocity_flat L s b t u H h).congr fun _ ↦ by rw [norm_sub_rev]

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

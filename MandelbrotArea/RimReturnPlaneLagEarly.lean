module

public import MandelbrotArea.RimReturnPlaneLagBlocked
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
# Derivative bounds for all nearby earlier visits at nonresonant returns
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

open Gap.Rotor Gap.RigidReturn.Extension
variable {ζ₁ κ₁ : ℝ} {q : ℕ} {𝒜 : ℕ → ℝ}

variable {C₁ : ι → ℂ} {a₁ D₁ : ι → ℝ} {L₀' : Ultrafilter ι}

open Sweep.NearlyNeutral
variable {l₀ b₁ l₁ : ℕ}

/-- A return with slope close to a prescribed nonzero number of
infinite multiplicative order excludes every weak visit at comparable
or earlier times. Closeness is tested after the last squaring. -/
public theorem early_floor (t : 1 ≤ T) (g : 0 < η)
    (v : a ≠ 0) (f : ∀ n : ℕ, 0 < n → a^n ≠ 1) (b : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℂ} {k n q l : ℕ} {L : ℝ},
      Base c k L → InfiniteReturns c → 0 < n → n ≤ k → 0 < q → n+q ≤ k+1 →
      dist (critical n c) c ≤ T*L^2 → dist (critical (n+q) c) c ≤ T*L^2 →
      η ≤ ‖dyn c n‖ → dist (critical (n+q) c) (critical n c) ≤ δ*L^2 →
      dist (mulAt c (critical n c) q) a ≤ δ →
      0 < l → l ≤ k+1 → l ≤ b*n → dist (critical l c) (critical n c) ≤ δ*L^2 →
        δ ≤ ‖dyn c l‖ := by
  have W (α : ℝ) : ∃ ε : ℝ, ∃ N : ℕ, 0 < ε ∧ ε ≤ 1 ∧
      (0 < α → α ≤ 1 →
    ∀ {c : ℂ} {k n q i m : ℕ} {L κ : ℝ},
      Base c k L → InfiniteReturns c → 0 < n → n ≤ k → 0 < q → n+q ≤ k+1 →
      dist (critical n c) c ≤ T*L^2 → dist (critical (n+q) c) c ≤ T*L^2 →
      η ≤ ‖dyn c n‖ → dist (critical (n+q) c) (critical n c) ≤ ε*L^2 →
      dist (mulAt c (critical n c) q) a ≤ ε →
      i ≤ n → N*i ≤ k+1 → Balanced c k i m L (T+1) κ ε α →
      dist (critical m c) (critical n c) ≤ ε*L^2 → False ) := by
    by_cases A : 0 < α ∧ α ≤ 1
    · obtain ⟨d,N,p,h,U⟩ := blocked_at t g v f A.1 A.2
      exact ⟨d,N,p,h,fun _ _ ↦ U⟩
    exact ⟨1,0,one_pos,le_rfl,fun p h ↦ (A ⟨p,h⟩).elim⟩
  choose e D o d H using W
  let κ := 1/(32768*(T+1))
  have p : 0 < κ := by unfold κ; positivity
  have w : 32768*κ ≤ 1 := by unfold κ; field_simp; linarith only [t]
  have u : 1024*κ*(T+1) ≤ 1 := by unfold κ; field_simp; norm_num
  obtain ⟨θ,r,M,y,Y,h,F⟩ := tailored t p w u (e:=e) (fun _ _ _ ↦ ⟨o _,d _⟩) D
  obtain ⟨z,A,J⟩ := Sweep.Packet.fraction (max (b+1) M) (show 1 ≤ T+1 by linarith only [t])
    (half_pos y)
  let δ := min r (min (θ/2) z)
  have s₀ : δ ≤ r := min_le_left ..
  have R : δ ≤ θ/2 := (min_le_right ..).trans (min_le_left ..)
  have P : δ ≤ z := (min_le_right ..).trans (min_le_right ..)
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro c k n q l L B s n₀ n₁ j₀ j₁ X Z E V K O I C Q
  by_contra! U
  have G : dist (critical l c) c ≤ (T+1)*L^2 := by
    linarith only [X,Q,dist_triangle (critical l c) (critical n c) c,
      mul_le_mul_of_nonneg_right (show δ ≤ 1 by linarith only [R,Y]) (sq_nonneg L)]
  obtain ⟨j,_,j₂,j₃,j₄,j₅⟩ := J B s O I (U.le.trans P) G
  have Ω : j ≤ n := by
    have S := ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans j₃).trans C
    rw [Nat.succ_mul] at S
    by_contra! A
    have := Nat.mul_le_mul_left b A.le
    omega
  have A₀ : dist (critical j c) (critical n c) ≤ θ*L^2 := by
    linarith only [Q,Sweep.Packet.first_le.trans j₅,dist_triangle (critical j c) (critical l c)
      (critical n c),mul_le_mul_of_nonneg_right R (sq_nonneg L)]
  obtain ⟨α,a₁,a₂,a₃,a₄,i,i₁,m,G₁,G₂⟩ := F B s (j₂.trans I)
    ⟨j₄.trans (half_le_self y.le),A₀⟩ X
  exact H α a₁ a₂ B s n₀ n₁ j₀ j₁ X Z E
    (V.trans (mul_le_mul_of_nonneg_right (s₀.trans a₃) (sq_nonneg L))) (K.trans (s₀.trans a₃))
    (i₁.trans Ω) ((Nat.mul_le_mul (a₄.trans (le_max_right ..)) i₁).trans (j₃.trans I)) G₁ G₂

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

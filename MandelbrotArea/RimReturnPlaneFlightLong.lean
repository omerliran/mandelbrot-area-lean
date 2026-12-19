module

public import MandelbrotArea.RimReturnPlaneFlightUniform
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
# Only returns beyond the shield need a dynamical assumption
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
@[expose] public def Long (c : ℂ) (k : ℕ) (M : ℝ) (x : ℂ) (t ε : ℝ) :=
  ∀ z ∈ sphere x t, ∀ y ∈ closedBall (critical k c*z) (‖critical k c‖*ε),
    ∀ n : ℕ, k < n → (quad c)^[n] y ∈ closedBall (critical k c*z) (‖critical k c‖*ε) →
    (∀ i < n, (quad c)^[i] y ∉ reference c k M) →
    10^20 ≤ ‖deriv ((quad c)^[n]) y‖ ∧
      ∃ g, Lift c g ((quad c)^[n] y) n (‖critical k c‖*ε) ∧ g ((quad c)^[n] y) = y

@[expose] public def Late (c : ℂ) (k : ℕ) (M : ℝ) (Γ : ℝ → ℝ) :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x : ℂ, closedBall x δ ⊆ patch c k (1/δ) →
    ∃ t ∈ Icc (δ/2) δ, Long c k M x t (Γ δ)

public lemma combine (s : InfiniteReturns c) (h : Long c k M x t ε) (p : 0 < ε)
    (q : 0 < r) (u : 0 < d) (l : 0 ≤ t) (a : dist d t < ε/2)
    (f : ∀ z ∈ sphere x d, Short c k z r) :
    FreeCircle c k M x d (min r (ε/2)) := by
  have W := norm_pos_iff.mpr (s.no_center k)
  have E := mul_pos W (lt_min q (half_pos p))
  intro z i y j n n₀ b A
  rcases le_or_gt n k with v|v
  · have L := mul_le_mul_of_nonneg_left (min_le_left r (ε/2)) W.le
    obtain ⟨J,g,G,T⟩ := f z i y (closedBall_subset_closedBall L j) n n₀ v
      (closedBall_subset_closedBall L b)
    exact ⟨J,g,Lift_small G E L,T⟩
  obtain ⟨z₀,m,f₀⟩ := shift_circle i u l
  have I : closedBall (critical k c*z) (‖critical k c‖*min r (ε/2)) ⊆
      closedBall (critical k c*z₀) (‖critical k c‖*ε) := by
    apply closedBall_subset_closedBall'
    rw [dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm,dist_comm z z₀,f₀,dist_comm t d]
    linarith only [mul_le_mul_of_nonneg_left a.le W.le,
      mul_le_mul_of_nonneg_left (min_le_right r (ε/2)) W.le]
  obtain ⟨J,g,G,T⟩ := h _ m _ (I j) _ v (I b) A
  exact ⟨J,g,Lift_small G E (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (half_le_self p.le)) W.le),T⟩

public theorem promote (s : InfiniteReturns c) (B : ℝ)
    (g : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t) :
    ∃ Δ : ℝ → ℝ, (∀ t, 0 < t → t ≤ 1 → 0 < Δ t) ∧ ∀ {k : ℕ} {M : ℝ},
      Shielded c k B → Late c k M Γ → Rings c k M Δ := by
  choose f p H using fun δ i a ↦ short s B (δ:=δ) i (half_pos (g δ i a))
  let Δ := fun δ ↦ if j : 0 < δ ∧ δ ≤ 1 then min (f δ j.1 j.2) (Γ δ/2) else 1
  refine ⟨Δ,?_,?_⟩
  · intro t u v
    rw [show Δ t = _ from dite_eq_left (And.intro u v)]
    exact lt_min (p t u v) (half_pos (g t u v))
  intro k M W V δ i a x X
  obtain ⟨t,u,Y⟩ := V δ i a x X
  obtain ⟨r,m,d,Q⟩ := H δ i a W X u
  refine ⟨r,m,?_⟩
  rw [show Δ δ = _ from dite_eq_left (And.intro i a)]
  exact combine s Y (g δ i a) (p δ i a) ((half_pos i).trans_le m.1)
    ((half_pos i).le.trans u.1) d Q

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

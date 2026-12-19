module

public import MandelbrotArea.SurgeryFlightPressureMarker
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Uniform normalization from the marked multiplier
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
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

public theorem adapt (d : 0 < δ) (a : 0 < α) (e : 0 < θ)
    (b : 0 < A) (m : 1 ≤ T) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {G : ℂ → ℂ} {p : ℂ} {x y : ℝ},
    AnalyticOnNhd ℂ G (ball 0 1) → InjOn G (ball 0 1) →
    ‖p‖ ≤ 1-δ → G p = 0 → α ≤ x → x ≤ A →
    1 ≤ y → y ≤ T → x*‖deriv G p‖ = y →
    Family G K ∧ 1 ≤ K*(1-‖p‖) ∧ y ≤ K ∧ 1 ≤ K*θ := by
  obtain ⟨C,q,D⟩ := Sweep.Branches.Power.Diameter.transport d
  let W := C*(T/α)
  let K := max (max T (max (1/δ) (1/θ))) (max (max W (W/δ^2)) (A*C))
  have f : T ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have g : 1/δ ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have h : 1/θ ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have i : W ≤ K :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have j : W/δ^2 ≤ K :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have k : A*C ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have p₀ := one_pos.trans_le m
  have w : 0 ≤ W := by unfold W; positivity
  refine ⟨K,m.trans f,?_⟩
  intro G p x y u v t z l r o s X
  have n : ‖p‖ < 1 := by linarith only [t,d]
  have Y : ‖(0:ℂ)‖ ≤ 1-δ := (by rw [norm_zero]; exact (norm_nonneg _).trans t)
  have H : ‖deriv G p‖ ≤ T/α := by
    rw [le_div_iff₀ a]
    linarith only [X,s,mul_le_mul_of_nonneg_right l (norm_nonneg (deriv G p))]
  have J := (D u v Y t).trans (mul_le_mul_of_nonneg_left H q.le)
  refine ⟨⟨u,v,?_,J.trans i,?_⟩,
    ((div_le_iff₀ d).mp g).trans (mul_le_mul_of_nonneg_left
      (by linarith only [t]) (p₀.le.trans f)),s.trans f,(div_le_iff₀ e).mp h⟩
  · have L := Univalent.growth u v n
    rw [z,zero_sub,norm_neg] at L
    exact L.trans ((div_le_div₀ w ((mul_le_of_le_one_right (norm_nonneg _) n.le).trans J)
      (sq_pos_of_pos d) (pow_le_pow_left₀ d.le (by linarith only [t]) _)).trans j)
  linarith only [o,X,mul_le_mul_of_nonneg_right r (norm_nonneg (deriv G p)),
    mul_le_mul_of_nonneg_left (D u v t Y) b.le,
    mul_le_mul_of_nonneg_right k (norm_nonneg (deriv G 0))]

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

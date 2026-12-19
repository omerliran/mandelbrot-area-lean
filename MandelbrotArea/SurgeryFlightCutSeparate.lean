module

public import MandelbrotArea.SurgeryFlightCutBare
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# Simultaneous terminal separation on a tower
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightCut

open Visits Expansion Julia Envelope Recurrence Rescaling.Span.Powers
open QuadTransfer QuadTransfer.Cutoff
open FlightWindow
open scoped Classical

variable {q : ℕ} {b b' : ℕ → ℂ} {d θ η ρ : ℝ}
open Ramified.Landing.FullPull.Gap
open QuadTransfer.Bands.Test (Budget)
variable {μ ν ι γ : ℝ}

public theorem separate (a : 1 ≤ A) (b : 1 ≤ B) (p : 0 < δ) (v : 0 < η) (u : η ≤ 1) :
    ∃ θ ε : ℝ, 0 < θ ∧ 0 < ε ∧ ∀ {c x : ℂ} {k : ℕ} {r R : ℝ},
      Source c k r R A B δ → ball x (η*R) ⊆ ball c (R/128) →
      ∃ z : ℂ, ball z (θ*R) ⊆ ball x (η*R) ∧
        (∀ i < k, Avoid c k i (ball z (θ*R))) ∧
        ∀ y ∈ ball z (θ*R), ∀ i ≤ k, ε*r < dist (critical i c) ((quad c)^[k] y) := by
  obtain ⟨σ,h,F⟩ := FlightWindow.free a b p v u
  let γ := min σ 1
  have e : 0 < γ := by unfold γ; positivity
  obtain ⟨ι,j,H⟩ := FlightWindow.hole a b p (show 0 < γ/2 by positivity)
    (by linarith only [show γ ≤ 1 from min_le_right _ _])
  let θ := min (γ/2) (ι/128)
  refine ⟨θ,ι/2,by unfold θ; positivity,by positivity,?_⟩
  intro c x k r R Ω m
  have d := Ω.clear.pos
  obtain ⟨w,t,g⟩ := F Ω m
  have n : ball w (γ*R) ⊆ ball w (σ*R) :=
    ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) d.le)
  obtain ⟨z,l,f⟩ := H Ω (m (t (mem_ball_self (mul_pos h d))))
  have L : ball z (θ*R) ⊆ ball w (σ*R) :=
    (refine_ball l d (min_le_left _ _)).trans n
  refine ⟨z,L.trans t,fun i k ↦ (g i k).mono L,?_⟩
  intro y r' i k'
  have W := Ω.motion le_rfl (by rw [Ω.final]; linarith only [Ω.pos])
    (m (t (L (mem_ball_self (mul_pos (show 0 < θ by unfold θ; positivity) d)))))
    (m (t (L r'))) (show 0 ≤ θ by unfold θ; positivity) (mem_ball.mp r').le
  linarith only [f i k',W,
    dist_triangle (critical i c) ((quad c)^[k] y) ((quad c)^[k] z),
    mul_le_mul_of_nonneg_right (show θ ≤ ι/128 from min_le_right _ _) Ω.pos.le]

end FlightCut

end
end MandelbrotArea.Periods.Surgery

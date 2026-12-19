module

public import MandelbrotArea.SurgeryFlightCutSeparate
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
# Local towers with no cutoff corrections at either end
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
open QuadTransfer.Bands.Test
variable {X : ℝ}

public structure BareTower (c : ℂ) (k : ℕ) (t : ℝ) (U : Set ℂ) : Prop where
  tower : Flight.Tower c (k+1) U
  clear : ∀ y ∈ U, Bare c k t y ∧ Bare c k t ((quad c)^[k+1] y)

public theorem physical (a : 1 ≤ A) (b : 1 ≤ B) (d : 0 < δ) (p : 0 < η) (u : η ≤ 1) :
    ∃ θ μ : ℝ, 0 < θ ∧ θ ≤ η/2 ∧ 0 < μ ∧ 128*μ*A ≤ 1 ∧
      ∀ {c x : ℂ} {k : ℕ} {r R : ℝ}, Source c k r R A B δ → η*r ≤ ‖x‖ →
      ‖x‖+η*r ≤ 1/(128*A)*r →
      ∃ z ∈ ball x (η/2*r), BareTower c k (μ*r) (ball z (θ*r)) := by
  obtain ⟨σ,ε,q,v',H⟩ := separate a b d (show 0 < η^2/4 by positivity)
    (by linarith only [pow_le_pow_left₀ p.le u 2])
  let θ := min (η/4) (σ/(2*A))
  let μ := min (η/4) (min ε 1/(128*A))
  have e : 0 < θ := by unfold θ; positivity
  have m : θ ≤ η/2 := by linarith only [show θ ≤ η/4 from min_le_left _ _,p]
  have f : 2*θ*A ≤ σ := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*A)).mp
      (show θ ≤ σ/(2*A) from min_le_right _ _)]
  have j' : 0 < μ := by unfold μ; positivity
  have L : 128*μ*A ≤ min ε 1 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 128*A)).mp
      (show μ ≤ min ε 1/(128*A) from min_le_right _ _)]
  have K := L.trans (min_le_right _ _)
  refine ⟨θ,μ,e,m,j',K,?_⟩
  intro c x k r R Ω g h
  have y := Ω.pos
  have Z := capture (c:=c) p y Ω.width g
  have X : ball (quad c x) (η^2/4*R) ⊆ ball c (R/128) := by
    intro w j
    obtain ⟨v,t,rfl⟩ := Z j
    exact Ω.inside (short (ball_subset_ball (by linarith only [mul_pos p y]) t) h)
  obtain ⟨w,v,l,Q⟩ := H Ω X
  obtain ⟨z,t,rfl⟩ := Z (v (mem_ball_self (mul_pos q Ω.clear.pos)))
  obtain ⟨j,o⟩ := within y g t m
  have φ := Ω.square h (o (mem_ball_self (mul_pos e y))) o f
  refine ⟨z,t,Ω.tower (v.trans X) l j φ,?_⟩
  intro w n
  constructor
  · apply source_bare Ω j' K _ (short (o n) h)
    have T := (dist_triangle w z x).trans_lt (add_lt_add (mem_ball.mp n) (mem_ball.mp t))
    rw [dist_comm,dist_eq_norm] at T
    linarith only [norm_sub_norm_le x w,T,g,
      mul_le_mul_of_nonneg_right (show μ ≤ η/4 from min_le_left _ _) y.le,
      mul_le_mul_of_nonneg_right (show θ ≤ η/4 from min_le_left _ _) y.le]
  rw [iterate_succ_apply]
  apply target_bare Ω j' K (X (v (φ n)))
  exact fun i m ↦ (mul_le_mul_of_nonneg_right (L.trans (min_le_left _ _)) y.le).trans_lt
    (Q _ (φ n) i m)

end FlightCut

end
end MandelbrotArea.Periods.Surgery

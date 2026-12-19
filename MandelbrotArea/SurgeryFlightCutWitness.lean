module

public import MandelbrotArea.SurgeryFlightCutPhysical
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
# A deficit estimate for forms agreeing off the matched patches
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
variable {F G : ℂ → ℂ}

public theorem witness (a : 1 ≤ A) (b : 1 ≤ B) (d : 0 < δ) (p : 0 < η) (u : η ≤ 1) :
    ∃ θ μ : ℝ, 0 < θ ∧ 0 < μ ∧ 128*μ*A ≤ 1 ∧
      ∀ {c x : ℂ} {k : ℕ} {r R : ℝ} {F G : ℂ → ℂ} {X ε : ℝ},
      Source c k r R A B δ → η ≤ ‖x‖ → ‖x‖+η ≤ 1/(128*A) →
      Budget c 0 F X → (∀ z, Bare c k (μ*r) z → F z = G z) → 4*X < θ^2*π*ε →
      ∃ z ∈ ball x η, Flight.deficit (critical k c^2*G (critical k c*z))
       (critical k c^2*((mulAt c (critical k c*z) (k+1))^2*
         G ((quad c)^[k+1] (critical k c*z)))) < ε := by
  obtain ⟨θ,μ,f,m,g,l,H⟩ := physical a b d p u
  refine ⟨θ,μ,f,g,l,?_⟩
  intro c x k r R F G X ε Ω v w h e j
  have y := Ω.pos
  have o := Ω.returns.no_center k
  obtain ⟨t,i,Q⟩ := H (x:=critical k c*x) Ω
    (by rw [norm_mul,Ω.final,mul_comm η]; exact mul_le_mul_of_nonneg_left v y.le)
    (by rw [norm_mul,Ω.final]; linarith only [mul_le_mul_of_nonneg_right w y.le])
  have b₀ : t/critical k c ∈ ball x (η/2) := by
    rw [mem_ball,dist_eq_norm,div_sub' o,norm_div,Ω.final,div_lt_iff₀ y]
    rwa [mem_ball,dist_eq_norm] at i
  have T : BareTower c k (μ*r) (ball (critical k c*(t/critical k c)) (‖critical k c‖*θ)) := by
    rw [mul_div_cancel₀ _ o,Ω.final,mul_comm r]
    exact Q
  obtain ⟨z,n,W⟩ := Flight.witness h (critical_bound Ω.returns.exceptional_mem.1 0) f o j T.tower
  have Z := T.clear (critical k c*z) (by
    rw [mem_ball,dist_eq_norm,← mul_sub,norm_mul]
    exact mul_lt_mul_of_pos_left (by rwa [mem_ball,dist_eq_norm] at n) (norm_pos_iff.mpr o))
  rw [e _ Z.1,e _ Z.2] at W
  exact ⟨z,mem_ball.mpr (by
    linarith only [mem_ball.mp b₀,mem_ball.mp n,m,dist_triangle z (t/critical k c) x]),W⟩

end FlightCut

end
end MandelbrotArea.Periods.Surgery

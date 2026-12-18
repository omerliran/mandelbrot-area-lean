module

public import MandelbrotArea.LastOrbitRadius
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A single escaping point detects nonrecurrence on the Julia set

If the critical orbit avoids the disk of radius δ and one point
within a universal multiple of δ² of c escapes, the critical point
is on the Julia set. No assumption on periodic points is used.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Recurrence
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

public theorem Shield.origin (s : Shield c U) : (0:ℂ) ∈ frontier (body c) := by
  refine ⟨subset_closure (Julia.origin s.mem),fun v ↦ ?_⟩
  have a : c ∈ interior (body c) := by
    simpa [point,quad] using interior_forward v 1
  obtain ⟨B,d⟩ := interior_bound a
  have p : 0 < B := (by simp [mulAt,orbit] : 0 < ‖mulAt c c 0‖).trans_le (d _)
  obtain ⟨y,k,e,F,t,l⟩ := rim_limit s.mem
  obtain ⟨r,u,b⟩ := s.guard k
  obtain ⟨z,m,w⟩ := near_rim s.mem e (by positivity : 0 < r/8)
  obtain ⟨i,o,f⟩ := ((t.eventually (w (16*B) (by positivity))).and
    (Metric.tendsto_nhds.mp l (r/8) (by positivity))).exists
  simp only [critical_eq] at f
  have h : Guard U ((quad c)^[F i] c) (r/2) := by
    refine ⟨half_pos u,fun x m ↦ b (mem_ball.mpr ?_)⟩
    linarith [mem_ball.mp m,dist_triangle x ((quad c)^[F i] c) y]
  obtain ⟨g,G,j⟩ := s.on_post (show c ∈ post c from ⟨0,rfl⟩) h
  obtain ⟨a,_,q,x⟩ := G.locate (v:=z) (by
    linarith [dist_triangle_right z ((quad c)^[F i] c) y,mem_ball.mp m])
  rw [j] at x
  linarith [o _ q,d (F i)]

public theorem criterion :
    ∃ A : ℝ, 0 < A ∧ ∀ c ∈ M, ∀ δ : ℝ, 0 < δ → (∀ i, δ ≤ ‖critical i c‖) →
      (Nonrecurrent c ↔ ∃ z, dist z c ≤ A*δ^2 ∧ z ∉ body c) := by
  obtain ⟨I,t⟩ := net
  let A : ℝ := 1/(10^I.card+2)
  have d : 0 < A := by unfold A; positivity
  refine ⟨A,d,fun c h δ p f ↦ ⟨fun v ↦ ?_,?_⟩⟩
  · obtain ⟨z,b,l⟩ := escape_near (show c ∈ frontier (body c) from
      v.post_boundary (subset_closure ⟨0,rfl⟩)) (mul_pos d (sq_pos_of_pos p))
    exact ⟨z,(mem_ball.mp b).le,l⟩
  rintro ⟨z,m,k⟩
  have l : z ∈ ball c (δ^2/(10^I.card+1)) := by
    refine mem_ball.mpr (m.trans_lt ?_)
    rw [show A = 1/(10^I.card+2) from rfl,mul_comm,← div_eq_mul_one_div]
    exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  obtain ⟨_,v⟩ := make_shield h p f t l k
  refine ⟨h,v.origin,fun w ↦ ?_⟩
  obtain ⟨x,⟨i,rfl⟩,u⟩ := Metric.mem_closure_iff.mp w δ p
  rw [dist_comm,dist_zero_right] at u
  exact u.not_ge (f i)

end
end MandelbrotArea.Periods.Renorm.Recurrence

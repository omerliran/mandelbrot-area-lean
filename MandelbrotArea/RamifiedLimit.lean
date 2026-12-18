module

public import MandelbrotArea.RamifiedUniform
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Small nonzero preimages recover the distance to the exterior, uniformly in the parameter
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}

public theorem regular_inside (s : c ∉ attracting) (_p : 0 < n)
    (e : (quad c)^[n] z = 0) : Regular c z n (infDist c Mᶜ) := by
  rcases eq_or_lt_of_le (infDist_nonneg (x := c) (s := Mᶜ)) with l|l
  · rw [← l]
    exact ⟨fun _ ↦ z,⟨analyticOnNhd_const,by simp⟩,rfl⟩
  apply moving _ le_rfl e l
  intro x d i _ h
  obtain ⟨H,u,_⟩ := LocalSize.hit h
  obtain ⟨y,v,w⟩ := LocalSize.exterior_near s H
  rw [u,dist_comm c] at w
  have q : infDist c Mᶜ ≤ dist y c := by
    rw [dist_comm]
    exact infDist_le_dist_of_mem v
  exact q.not_gt (w.trans (mem_ball.mp d))

public lemma lower_reach (s : c ∉ attracting) (p : 0 < n)
    (e : (quad c)^[n] z = 0) : infDist c Mᶜ ≤ reach c z n :=
  le_csSup (bounded c z p) (regular_inside s p e)

public theorem uniform_reach (u : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c z : ℂ} {n : ℕ}, c ∈ exceptional → 0 < n →
      (quad c)^[n] z = 0 → ‖z‖ < δ → dist (reach c z n) (infDist c Mᶜ) < ε := by
  obtain ⟨δ,d,h⟩ := uniform (half_pos u)
  refine ⟨δ,d,?_⟩
  intro c z n s p e v
  have l := lower_reach s.2 p e
  have m : reach c z n ≤ infDist c Mᶜ + ε/2 :=
    csSup_le ⟨_,regular_inside s.2 p e⟩ fun _ r ↦
      le_of_not_ge (fun a ↦ v.not_ge (h s.1 s.1 p a r))
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr l)]
  linarith only [m,u]

public theorem limit {ι : Type*} {l : Filter ι} {Z C : ι → ℂ} {N : ι → ℕ}
    (s : ∀ᶠ i in l, C i ∈ exceptional ∧ 0 < N i ∧ (quad (C i))^[N i] (Z i) = 0)
    (v : Tendsto Z l (𝓝 0)) :
    Tendsto (fun i ↦ reach (C i) (Z i) (N i) - infDist (C i) Mᶜ) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε p ↦ ?_
  obtain ⟨δ,d,h⟩ := uniform_reach p
  filter_upwards [s,v.eventually (ball_mem_nhds 0 d)] with i q a
  rw [dist_zero_right,← dist_eq_norm]
  exact h q.1 q.2.1 q.2.2 (mem_ball_zero_iff.mp a)

public theorem boundary_reach (u : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c z : ℂ} {n : ℕ}, c ∈ exceptional → c ∈ frontier M →
      0 < n → (quad c)^[n] z = 0 → ‖z‖ < δ → reach c z n < ε := by
  obtain ⟨δ,d,h⟩ := uniform_reach u
  refine ⟨δ,d,?_⟩
  intro c z n s t p e v
  rw [frontier_eq_closure_inter_closure] at t
  have y := h s p e v
  rw [infDist_zero_of_mem_closure t.2,dist_zero_right] at y
  exact (Real.le_norm_self _).trans_lt y

end
end MandelbrotArea.Periods.Ramified

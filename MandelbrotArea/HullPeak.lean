module

public import MandelbrotArea.HullTests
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
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A boundary patch forces an interior contact

Place a pole just outside the hull near the patch. Dividing a
separating function by the distance factor makes its boundary
norm small compared with its value near the closest point.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R M : ℝ} {q i j n : ℕ}

public lemma pole (k : IsCompact (closure D)) (p : 0 < r)
    (y : ℂ) (e : y ∉ closure D)
    (w : ∀ z ∈ closure D, r ≤ dist z y) (h : Differentiable ℂ f)
    (m : ∀ z ∈ frontier D, ‖f z‖ * r ≤ dist z y) (u : x ∈ D) :
    ‖f x‖ * r ≤ dist x y := by
  let g := fun z ↦ f z / (z-y)
  have d : DiffContOnCl ℂ g D := by
    apply DifferentiableOn.diffContOnCl
    intro z a
    exact ((h z).div (differentiableAt_id.sub_const y)
      (sub_ne_zero.mpr (show z ≠ y from fun l ↦ e (l ▸ a)))).differentiableWithinAt
  have norm (z : ℂ) (v : z ∈ closure D) : ‖g z‖ ≤ 1/r ↔ ‖f z‖ * r ≤ dist z y := by
    unfold g
    rw [norm_div,← dist_eq_norm,div_le_div_iff₀ (p.trans_le (w z v)) p,one_mul]
  exact (norm x (subset_closure u)).mp (Complex.norm_le_of_forall_mem_frontier_norm_le
    (k.isBounded.subset subset_closure) d (fun z a ↦ (norm _ a.1).mpr (m z a)) (subset_closure u))

public theorem patch (t : Tested A H) (k : IsCompact (closure D)) (p : closure D ⊆ H)
    (m : b ∈ frontier D) (v : b ∈ closure (closure D)ᶜ)
    (u : ∀ᶠ z in 𝓝 b, z ∈ frontier D → z ∈ A) :
    (D ∩ A).Nonempty := by
  obtain ⟨M,d,U,o,s,g⟩ := t.test
  have a : b ∈ A := u.self_of_nhds m
  obtain ⟨R,q,r⟩ := Metric.mem_nhds_iff.mp (inter_mem (o.mem_nhds (s a)) u)
  have j : 0 < M := by linarith
  obtain ⟨y,e,l⟩ := Metric.mem_closure_iff.mp v (R/(4*M)) (by positivity)
  rw [dist_comm,lt_div_iff₀ (by positivity)] at l
  have c : dist y b < R/4 := by nlinarith [show 0 ≤ dist y b from dist_nonneg]
  obtain ⟨z,i,h⟩ := k.exists_isMinOn ⟨b,m.1⟩ (continuous_id.dist (continuous_const (y:=y))).continuousOn
  have w (x) (f : x ∈ closure D) : dist z y ≤ dist x y := h f
  have f : 0 < dist z y := dist_pos.mpr (fun a ↦ e (a ▸ i))
  obtain ⟨x,xm,xz⟩ := Metric.mem_closure_iff.mp i (dist z y) f
  have kx : dist x y < 2*dist z y := by linarith [dist_triangle_left x y z,dist_comm z y,dist_comm z x]
  have ux : x ∈ ball b R := by
    rw [mem_ball]
    linarith [dist_triangle x y b,w _ m.1,dist_comm b y]
  refine ⟨x,xm,?_⟩
  by_contra no
  obtain ⟨F,J,W,L,T⟩ := g x (r ux).1 (p (subset_closure xm)) no
  have small (i) (hi : i ∈ frontier D) : ‖F i‖ * dist z y ≤ dist i y := by
    by_cases n : i ∈ ball b R
    · exact (mul_le_of_le_one_left f.le (W _ ((r n).2 hi))).trans (w _ hi.1)
    have s : R ≤ dist i b := not_lt.mp (mt mem_ball.mpr n)
    refine (mul_le_mul (L i (p hi.1)) (w _ m.1) f.le j.le).trans ?_
    rw [dist_comm b y]
    linarith [dist_triangle i y b]
  exact kx.not_ge ((mul_le_mul_of_nonneg_right T.le f.le).trans (pole k f y e w J small xm))

end
end MandelbrotArea.Periods.Renorm.Envelope

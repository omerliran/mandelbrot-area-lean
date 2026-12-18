module

public import MandelbrotArea.RimReturnBoundary
public import MandelbrotArea.UniformOmissions
public import MandelbrotArea.CuspMultiplier
import Mathlib.Analysis.Complex.Liouville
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
# Propagation of a small derivative along a disk omitting two values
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


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Barrier

public theorem slope (u : 0 < α) (w : α < 1) (b : 1 ≤ B) :
    ∃ M : ℝ, 0 < M ∧ ∀ {f}, Omits f 0 1 → ‖f 0‖ ≤ B →
      ∀ z ∈ ball 0 α, ‖deriv f z‖ ≤ M := by
  let d := (1-α)/2
  let L := 2*(α+d)/d
  have p : 0 < d := by unfold d;linarith only [w]
  have q : Core 0 1 (α+d) d L := by
    refine ⟨p,by unfold d;linarith only [w],?_⟩
    unfold L
    rw [mul_div_cancel₀ _ p.ne']
  have z := one_pos.trans_le (Punctures.cost_one b L)
  refine ⟨Punctures.cost L B / d,by positivity,?_⟩
  intro f a e x y
  have t : closedBall x d ⊆ closedBall 0 (α+d) :=
    closedBall_subset_closedBall' (by linarith only [mem_ball.mp y])
  have H := a.ana.mono (t.trans (show closedBall (0:ℂ) (α+d) ⊆ ball 0 1 from
    fun _ p ↦ q.inside p))
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le p
    ((H.mono closure_ball_subset_closedBall).differentiableOn.diffContOnCl)
    (fun _ m ↦ q.apply (mem_closedBall_self (by positivity)) (t (sphere_subset_closedBall m))
      a b e)


public theorem transfer {M : ℝ} (p : 0 < r) (w : r < α) (m : 0 < M) (k : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {g : ℂ → ℂ}, AnalyticOnNhd ℂ g (ball 0 α) →
      (∀ x ∈ ball 0 α, g x ≠ 0) → (∀ x ∈ ball 0 α, ‖g x‖ ≤ M) →
      ‖g 0‖ < δ → ∀ x ∈ closedBall 0 r, ‖g x‖ < ε := by
  let D := α-r
  let L := 2*r/D
  let A := 1+2*M/ε
  have d : 0 < D := sub_pos.mpr w
  have q : Core 0 α r D L := by
    refine ⟨d,by unfold D;linarith only [w],?_⟩
    unfold L
    rw [mul_div_cancel₀ _ d.ne']
  have j : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have K := one_pos.trans_le (Punctures.cost_one j L)
  refine ⟨2*M / Punctures.cost L A,by positivity,?_⟩
  intro g h y b e x l
  let G := fun z ↦ ((2*M:ℝ):ℂ)/(g z)
  have Z : 0 < 2*M := by positivity
  have o : Omits G 0 α := by
    refine ⟨fun z u ↦ analyticAt_const.div (h _ u) (y _ u),
      fun z u ↦ div_ne_zero (Complex.ofReal_ne_zero.mpr Z.ne') (y _ u),?_⟩
    intro z u t
    have H := congrArg norm ((div_eq_one_iff_eq (y _ u)).mp t)
    rw [Complex.norm_real,Real.norm_of_nonneg Z.le] at H
    linarith only [m,H,b _ u]
  have f (z : ℂ) : ‖G z‖ = 2*M/‖g z‖ := by
    rw [show G z = ((2*M:ℝ):ℂ)/(g z) from rfl,norm_div,Complex.norm_real,
      Real.norm_of_nonneg Z.le]
  by_contra! i
  have V : ‖G x‖ ≤ A := by
    rw [f]
    exact (div_le_div_of_nonneg_left Z.le k i).trans (le_add_of_nonneg_left one_pos.le)
  have H := q.apply l (mem_closedBall_self p.le) o j V
  rw [f,div_le_iff₀ (norm_pos_iff.mpr (y _ (mem_ball_self (p.trans w))))] at H
  linarith only [H,(lt_div_iff₀ K).mp e]

end Barrier

/-- A two-value omission and absence of critical points transport
smallness of the derivative to any compact subdisk. -/
public theorem Barrier.small (p : 0 < r) (t : r < 1) (k : 0 < ε) (b : 1 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {f}, Omits f 0 1 → ‖f 0‖ ≤ B →
      (∀ z ∈ disk, deriv f z ≠ 0) → ‖deriv f 0‖ < δ →
      ∀ x ∈ closedBall 0 r, dist (f x) (f 0) ≤ ε := by
  let α := (1+r)/2
  have w : r < α := by unfold α;linarith only [t]
  have q : α < 1 := by unfold α;linarith only [t]
  obtain ⟨M,m,h⟩ := Barrier.slope (p.trans w) q b
  obtain ⟨δ,d,j⟩ := Barrier.transfer p w m k
  refine ⟨δ,d,?_⟩
  intro f y z v e x l
  have H := j (y.ana.deriv.mono (ball_subset_ball q.le))
    (fun _ a ↦ v _ (ball_subset_ball q.le a)) (h y z) e
  have L := (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (fun z g ↦ (y.ana z (closedBall_subset_ball t g)).differentiableAt)
    (fun z g ↦ (H z g).le) (mem_closedBall_self p.le) l
  rw [sub_zero] at L
  rw [dist_eq_norm]
  exact L.trans (mul_le_of_le_one_right k.le ((mem_closedBall_zero_iff.mp l).trans t.le))

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

module

public import MandelbrotArea.RimReturnExteriorList
public import MandelbrotArea.UniformOmissions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
# A one-sided packing theorem in a twice punctured plane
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

namespace Exterior
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

@[expose] public def ambient (x y : ℂ) :=
  {z ∈ ball (0:ℂ) 4 | z ≠ x ∧ z ≠ y}

public lemma ambient_open (x y : ℂ) : IsOpen (ambient x y) :=
  isOpen_ball.inter (isOpen_ne_fun continuous_id continuous_const |>.inter
    (isOpen_ne_fun continuous_id continuous_const))

public lemma initial_disk (u : c ∈ ambient x y) :
    ∃ F : ℂ → ℂ, Projection c (ambient x y) F ∧ 0 < ‖deriv F 0‖ ∧
     MapsTo F (ball 0 (19999/20000)) (ambient x y) := by
  obtain ⟨ρ,p,b⟩ := Metric.isOpen_iff.mp (ambient_open x y) c u
  have a : ambient x y ⊆ ball c 8 := by
    intro z l
    exact mem_ball.mpr ((dist_triangle_right z c 0).trans_lt
      (by linarith only [mem_ball.mp l.1,mem_ball.mp u.1]))
  obtain ⟨F,k,m⟩ := finite_avoidance (by norm_num : 0 < (19999/20000:ℝ))
    (by norm_num) p b (by norm_num) a
  exact ⟨F,k,p.trans_le (k.lower p b),m⟩

@[expose] public def priceCap (B : ℝ) := B*(Punctures.cost 50000 B+B)

public lemma cap_one (h : 1 ≤ B) : 1 ≤ priceCap B :=
  one_le_mul_of_one_le_of_one_le h ((Punctures.cost_one h _).trans
    (le_add_of_nonneg_right (zero_lt_one.trans_le h).le))

public lemma protected_bound (h : AnalyticOnNhd ℂ F disk) (a : F 0 = c)
    (u : MapsTo F (ball 0 (19999/20000)) (ambient x y))
    (j : y ≠ x) (b : 1 ≤ B) (v : dist c x ≤ B*dist y x)
    (w : dist y x ≤ B*r) (m : z ∈ ball (0:ℂ) (9999/10000)) :
    dist (F z) c ≤ priceCap B*r := by
  let g := fun l ↦ (F l-x)/(y-x)
  have n := sub_ne_zero.mpr j
  have t : Omits g 0 (19999/20000) := by
    refine ⟨fun _ i ↦ ((h _ (ball_subset_ball (by norm_num :
      (19999/20000:ℝ) ≤ 1) i)).sub analyticAt_const).div_const,?_,?_⟩
    · exact fun l i ↦ div_ne_zero (sub_ne_zero.mpr (u i).2.1) n
    exact fun l i e ↦ (u i).2.2 (sub_left_injective ((div_eq_one_iff_eq n).mp e))
  have s : Core 0 (19999/20000) (9999/10000) (1/20000) 50000 :=
    ⟨by norm_num,by norm_num,by norm_num⟩
  have g₀ : ‖g 0‖ ≤ B := by
    rw [show g 0 = (F 0-x)/(y-x) from rfl,a,norm_div,div_le_iff₀ (norm_pos_iff.mpr n)]
    simpa only [dist_eq_norm] using v
  have k := s.apply (mem_closedBall_self (by norm_num)) (ball_subset_closedBall m) t b g₀
  unfold g at k
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr n),← dist_eq_norm,← dist_eq_norm] at k
  refine (dist_triangle_right (F z) c x).trans ?_
  have d := zero_lt_one.trans_le (Punctures.cost_one b 50000)
  have e := zero_lt_one.trans_le b
  unfold priceCap
  linarith only [k,v,mul_le_mul_of_nonneg_left w d.le,mul_le_mul_of_nonneg_left w e.le]

public theorem packing (h : Ordered c (ambient x y) I Y X)
    (j : y ≠ x) (b : 1 ≤ B) (v : dist c x ≤ B*dist y x)
    (w : dist y x ≤ B*r) (f : ∀ i ∈ I, priceCap B*r < dist (Y i 0) c) :
    cost I X ≤ 1/100 := by
  rcases I.eq_empty_or_nonempty with rfl|⟨i,u⟩
  · norm_num [cost]
  have m : c ∈ ambient x y := by rw [← h.common i u]; exact h.into i u (h.mark i u)
  obtain ⟨F,p,d,a⟩ := initial_disk m
  refine h.bound p d (fun z l ↦
    ⟨a (ball_subset_ball (by norm_num : (9999/10000:ℝ) ≤ 19999/20000) l),?_⟩)
  intro k t e
  have q := protected_bound p.ana p.at_zero a j b v w l
  rw [e] at q
  exact (f k t).not_ge q

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

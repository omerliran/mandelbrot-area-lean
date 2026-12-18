module

public import MandelbrotArea.FullPullInterior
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
# Earlier orbit images cannot fit in the same target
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

namespace Interior
variable (h : Interior c n S R r g)
include h

public lemma image_chart (l : i ≤ n) :
    Chart c R (n-i) (linear R) ((quad c)^[i] ∘ g) := by
  have e (z) (m : z ∈ disk) :
      (quad c)^[n-i] (((quad c)^[i] ∘ g) z) = linear R z := by
    rw [comp_apply,← iterate_add_apply,Nat.sub_add_cancel l,h.chart.solves _ m]
  refine ⟨h.chart.target,h.chart.base,h.chart.bound,⟨?_,?_⟩,e⟩
  · exact fun _ t ↦ ((Envelope.entire c i).analyticAt _).comp (h.chart.source.ana _ t)
  intro x a y b d
  apply h.chart.target.inj a b
  rw [← e _ a,← e _ b,d]

omit h in
public lemma witness (a : Contraction.First c R τ n S) (l : i < n) :
    ∃ y ∈ S, R ≤ ‖(quad c)^[i] y‖ := by
  by_contra! b
  exact a.earlier i l S ⟨a.wide.1,a.wide.2.1,
    fun z d ↦ mem_ball_zero_iff.mpr (b z d),a.wide.2.2.2⟩

public lemma avoids (l : i < n) :
    c ∉ ((quad c)^[i+1] ∘ g) '' disk := by
  rintro ⟨v,d,e⟩
  have k := h.chart.slope d
  have p := norm_pos_iff.mpr (h.chart.target.inj.deriv_ne_zero isOpen_ball d
    (h.chart.target.ana _ d))
  rw [← k] at p
  have a := point_nonzero (norm_pos_iff.mp
    (pos_of_mul_pos_left p (norm_nonneg _))) i l
  simp only [comp_apply,iterate_succ_apply',quad,add_eq_right] at e
  exact a (sq_eq_zero_iff.mp e)

public theorem guard_from (l : i < n) (p : 0 < B)
    (w : ∃ y ∈ S, B ≤ ‖(quad c)^[i] y‖) :
    B^2 ≤ stretch r * ‖(quad c)^[i] (g 0)‖^2 := by
  obtain ⟨y,m,k⟩ := w
  obtain ⟨v,d,e,t⟩ := h.coordinate m
  have u := (h.image_chart l).source.outside (h.avoids l) (mem_ball_zero_iff.mp d)
  have A := u.trans (mul_le_mul_of_nonneg_right (stretch_mono (norm_nonneg _) t h.upper)
    dist_nonneg)
  simp only [comp_apply,e,iterate_succ_apply',quad,dist_eq_norm,
    add_sub_cancel_right,norm_pow] at A
  exact (pow_le_pow_left₀ p.le k 2).trans A

public theorem guarded (a : Contraction.First c R τ n S) (l : i < n) :
    R^2 ≤ stretch r * ‖(quad c)^[i] (g 0)‖^2 :=
  h.guard_from l a.pos (witness a l)

end Interior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

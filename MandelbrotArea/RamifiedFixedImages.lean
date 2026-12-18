module

public import MandelbrotArea.RamifiedJumpScore
public import MandelbrotArea.FiniteTransversality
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
# A uniform separation from every fixed iterate of the critical point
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

private abbrev Params := ℂ × ℂ × ℂ × ℝ

private def imageAt (j : ℕ) (t : Params) := (quad t.2.1)^[j] t.2.2.1

private lemma image_cont (j : ℕ) : Continuous (imageAt j) := by
  induction j with
  | zero => exact continuous_snd.snd.fst
  | succ j h =>
    have e : imageAt (j+1) = fun t ↦ (imageAt j t)^2 + t.2.1 := by
      funext t
      rw [imageAt,iterate_succ_apply',quad];rfl
    rw [e]
    exact (h.pow 2).add continuous_snd.fst

public theorem fixed_images (l : 0 < j) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ {c x z : ℂ}, c ∈ exceptional → ‖x‖ ≤ 4 →
      dist c x ≤ infDist c Mᶜ + η → ‖z‖ < η → η < ‖(quad x)^[j] z‖ := by
  let K : Set Params := exceptional ×ˢ (closedBall (0:ℂ) 4 ×ˢ {((0:ℂ),(0:ℝ))})
  have k : IsCompact K :=
    SummableOrbit.compact_exceptional.prod ((isCompact_closedBall _ _).prod isCompact_singleton)
  let U := {t : Params | infDist t.1 Mᶜ + t.2.2.2 < dist t.1 t.2.1 ∨
    t.2.2.2 < ‖imageAt j t‖}
  have u : IsOpen U := (isOpen_lt (((continuous_infDist_pt Mᶜ).comp continuous_fst).add
    continuous_snd.snd.snd) (continuous_fst.dist continuous_snd.fst)).union
      (isOpen_lt continuous_snd.snd.snd (image_cont j).norm)
  have d : K ⊆ U := by
    rintro ⟨c,x,y⟩ ⟨s,_,e⟩
    change y = ((0:ℂ),(0:ℝ)) at e
    subst y
    change infDist c Mᶜ + 0 < dist c x ∨ 0 < ‖(quad x)^[j] 0‖
    rw [add_zero,norm_pos_iff]
    refine or_iff_not_imp_right.mpr fun h ↦ ?_
    have r := not_ne_iff.mp h
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
    rw [zero_start] at r
    obtain ⟨H,rfl,_⟩ := LocalSize.hit r
    exact beyond s.2 H
  obtain ⟨r,p,m⟩ := k.exists_thickening_subset_open u d
  let η := min (r/2) 1
  have a : 0 < η := lt_min (half_pos p) one_pos
  have b : η < r := (min_le_left _ _).trans_lt (half_lt_self p)
  refine ⟨η,a,min_le_right _ _,?_⟩
  intro c x z s h i g
  have v : (c,x,z,η) ∈ thickening r K := by
    refine mem_thickening_iff.mpr ⟨(c,x,0,0),⟨s,mem_closedBall_zero_iff.mpr h,rfl⟩,?_⟩
    simp only [Prod.dist_eq,dist_self,dist_zero_right,Real.norm_of_nonneg a.le,max_lt_iff]
    exact ⟨p,p,g.trans b,b⟩
  exact (m v).resolve_left i.not_gt

end
end MandelbrotArea.Periods.Ramified

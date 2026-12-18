module

public import MandelbrotArea.SurgeryHorizonRecenter
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# A precritical point at controlled depth inside the basin chart
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Horizon

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}


public lemma must_hit (a : AnalyticOnNhd ℂ f Renorm.disk) (m : MapsTo f Renorm.disk Renorm.disk)
    (l : ‖w‖ < 1) (b : f (w^2) = w) (p : 0 < τ) (t : τ ≤ 1) (q : τ/2 ≤ 1-‖w‖)
    (y : 1 ≤ (1+slack τ)*(‖deriv f (w^2)‖*(1+‖w‖^2))) :
    ∃ z ∈ Renorm.disk, τ^3/4096 ≤ 1-‖z‖ ∧ f z = 0 := by
  obtain ⟨h,_,k⟩ := slight p t
  have u : ‖w^2‖ < 1 := mem_ball_zero_iff.mp (disk_square (mem_ball_zero_iff.mpr l))
  obtain ⟨g,o,i,e,d,j⟩ := recenter u
    (show 0 < 1-slack τ by linarith only [k]) (sub_lt_self _ h)
  by_contra! r
  have v : ∀ z ∈ Renorm.disk, (f ∘ g) z ≠ 0 := by
    intro z hz
    apply r _ (i hz)
    have s := j z hz
    rw [sub_sub_cancel,norm_pow] at s
    have l := q.trans (Fringe.defect l).1
    have e := mul_le_mul_of_nonneg_right l h.le
    unfold slack at e s
    linarith only [s,e]
  obtain ⟨r,_,m₀,z⟩ := omitted (fun _ hx ↦ (a _ (i hx)).comp (o _ hx)) (m.comp i) v
  rw [comp_apply,e,b] at m₀
  rw [comp_apply,e,b,deriv_comp _ (a _ (i Charts.center_mem)).differentiableAt
    (o _ Charts.center_mem).differentiableAt,e,norm_mul,d,norm_pow] at z
  have s := mul_le_mul_of_nonneg_right (less p q m₀) (sub_nonneg.mpr l.le)
  have j : ‖deriv f (w^2)‖*(1+‖w‖^2)*(1-slack τ) ≤ 1-8*slack τ := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr
      (pow_lt_one₀ (norm_nonneg _) l (by decide : (2:ℕ) ≠ 0)))
    linarith only [s,z]
  linarith only [mul_le_mul_of_nonneg_right y (by linarith only [k] : 0 ≤ 1-slack τ),
    mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ 1+slack τ),sq_nonneg (slack τ),h]

public theorem Model.preimage (d : Model c p n U W φ ψ f w) :
    ∃ z ∈ Renorm.disk, (1-‖mulAt c p (n+1)‖)^3/4096 ≤ 1-‖z‖ ∧
      (quad c)^[n] (tailChart c n U ψ z) = 0 := by
  obtain ⟨z,b,r,m⟩ := must_hit d.analytic d.maps (mem_ball_zero_iff.mp d.inside)
    d.marked (sub_pos.mpr d.unit) (sub_le_self 1 (norm_nonneg _)) d.upper_w d.gain
  refine ⟨z,b,r,?_⟩
  rw [d.toCharts.tail_equation b,← d.lifts _ b,m,d.center]

end Horizon

end
end MandelbrotArea.Periods.Surgery

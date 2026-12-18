module

public import MandelbrotArea.SurgeryCircuitFixed
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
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
# A uniform derivative comparison after arbitrarily many circuits
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Circuit

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

/-- The normalized first return to the critical value domain fixes
the square of the coordinate of the marked periodic point. -/
public theorem lift (h : ReturnJet.Pull c p n U W φ ψ w) (k : ℕ) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f Renorm.disk ∧
      MapsTo f Renorm.disk Renorm.disk ∧ f (w^2) = w^2 ∧
      ∀ z ∈ Renorm.disk,
        (quad c)^[k*(n+1)] (tailChart c n U ψ z) = tailChart c n U ψ (f z) := by
  obtain ⟨g,a,t,e,i⟩ := h.transition
  induction k with
  | zero =>
    exact ⟨id,fun _ _ ↦ analyticAt_id,mapsTo_id _,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨f,u,m,v,j⟩ := ih
    refine ⟨fun z ↦ (g (f z))^2,fun z l ↦ ((a _ (m l)).comp (u _ l)).pow 2,
      fun _ l ↦ disk_square (t (m l)),by simp only [v,e],fun z l ↦ ?_⟩
    rw [Nat.succ_mul,add_comm,iterate_add_apply,j z l,iterate_succ_apply',
      h.toCharts.tail_equation (m l),h.toCharts.tail_value (t (m l)),i _ (m l)]

public theorem comparison (h : ReturnJet.Pull c p n U W φ ψ w)
    (k : ℕ) (y : i ≤ n) (l : s < 1) (v : 2*‖w‖ ≤ s*(1+‖w‖^2)) :
    (1-s)^2 * ‖dyn c (i+k*(n+1))‖ ≤ 16 * ‖dyn c i‖ := by
  obtain ⟨f,a,t,d,e⟩ := lift h k
  have F := h.toCharts
  have m := product a t l (after a t h.inside d l v) (F.track_analytic i) (F.track_inj y)
  have b : track c n U ψ (i+k*(n+1)) =ᶠ[𝓝 0] (track c n U ψ i ∘ f) := by
    filter_upwards [isOpen_ball.eventually_mem Charts.center_mem] with z u
    simp only [track,comp_apply,iterate_add_apply,e _ u]
  have r := b.deriv_eq
  rw [F.track_deriv,deriv_comp _ (F.track_analytic i _ (t Charts.center_mem)).differentiableAt
    (a 0 Charts.center_mem).differentiableAt] at r
  have j : 0 < ‖deriv (tailChart c n U ψ) 0‖ := norm_pos_iff.mpr
    (F.tail_inj.deriv_ne_zero isOpen_ball Charts.center_mem (F.tail_analytic _ Charts.center_mem))
  rw [mul_assoc,← norm_mul,F.track_deriv,norm_mul (dyn c i)] at m
  apply le_of_mul_le_mul_right _ j
  rw [mul_assoc,← norm_mul,r,mul_assoc 16]
  exact m

end Circuit

end
end MandelbrotArea.Periods.Surgery

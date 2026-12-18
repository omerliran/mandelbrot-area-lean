module

public import MandelbrotArea.SurgerySingleDeepClear
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# An inverse through the critical value just after the deep return
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace SingleDeep

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Ramified.Landing.FullPull


namespace Simple
variable (a₀ : Simple c j m r)
include a₀

public lemma prior_sq (u : i < j) : r^2 ≤ ‖critical i c‖^2 :=
  pow_le_pow_left₀ a₀.pos.le (by linarith only [a₀.prior _ u,a₀.pos]) _

public lemma late_sq (u : i+(j+1) < m) : r^2 ≤ ‖(quad c)^[i] (critical (j+1) c)‖^2 :=
  pow_le_pow_left₀ a₀.pos.le (a₀.late _ u) _

public lemma slope (u : i ≤ j) (u' : i+(j+1) ≤ m) (v : 0 < M) (y : ∀ k ≤ j, M ≤ ‖dyn c k‖) :
    M ≤ 4096*‖mulAt c (critical (j+1) c) i‖ := by
  have a := Cascade.positive a₀.outside j
  have b := a₀.near
  have w : ∀ k ≤ i, dist (critical (j+1) c) c ≤
      dist ((quad c)^[k] (critical (j+1) c)) c := by
    rintro (_|k) e
    · exact le_rfl
    rw [iterate_succ_apply',quad,dist_eq_norm (_+c),add_sub_cancel_right,norm_pow]
    exact b.trans (a₀.late_sq (by omega))
  have d := Cascade.lower a v (fun k t ↦ y k (t.trans u))
    (fun _ t ↦ b.trans (a₀.prior_sq (t.trans_le u))) w
  rw [(state _ _ _).2.deriv] at d
  apply le_of_mul_le_mul_left _ a
  rw [mul_left_comm,← mul_assoc]
  exact d

public lemma sibling (u : i ≤ j) (u' : i+(j+1) ≤ m) (t : 0 < d) (h : d ≤ r^2)
    (v : 0 < M) (y : ∀ k ≤ j, M ≤ ‖dyn c k‖) :
    Backward.Inverse c ((quad c)^[i] (critical (j+1) c)) (critical (j+1) c) i
      (d*M/1024) :=
  Cascade.shifted t v (fun k e ↦ y k (e.trans u))
    (fun _ e ↦ h.trans (a₀.prior_sq (e.trans_le u)))
    (fun _ e ↦ h.trans (a₀.late_sq (by omega)))

end Simple

end SingleDeep

end
end MandelbrotArea.Periods.Surgery

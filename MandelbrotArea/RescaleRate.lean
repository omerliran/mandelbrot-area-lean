module

public import MandelbrotArea.RescaleStep
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Dynamical derivative between two significant phases
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b M K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Window
variable (h : Window c n w v L R ε)
include h

public lemma at_zero (l : i < n) :
    HasDerivAt (fun z ↦ (quad c)^[i] (w+v*z)) ((quad c)^[i] w * deriv (L i) 0) 0 := by
  have t := ((h.regular _ l 0 (mem_ball_self h.radius)).differentiableAt.hasDerivAt.cexp
    ).const_mul ((quad c)^[i] w)
  rw [h.start _ l,Complex.exp_zero,one_mul] at t
  exact t.congr_of_eventuallyEq
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨_,ball_mem_nhds _ h.radius,h.repr _ l⟩)

public theorem chain (l : i+1+q < n) :
    ‖(quad c)^[i+1+q] w‖ * slope L (i+1+q) =
      ‖deriv ((quad c)^[q]) ((quad c)^[i+1] w)‖ * (2*‖(quad c)^[i] w‖^2 * slope L i) := by
  let F := fun z ↦ (quad c)^[i] (w+v*z)
  have b : HasDerivAt F ((quad c)^[i] w * deriv (L i) 0) 0 := h.at_zero (by omega)
  let A := fun z ↦ (quad c)^[i+1] (w+v*z)
  have t : HasDerivAt A (2* (quad c)^[i] w * ((quad c)^[i] w * deriv (L i) 0)) 0 := by
    simpa only [F,A,iterate_succ_apply',comp_def,quad,mul_zero,add_zero] using
      (quad_deriv c (F 0)).comp 0 b
  have u := ((iterate_entire c q _ (mem_univ (A 0))).differentiableAt.hasDerivAt.comp 0 t)
  have e := h.at_zero l
  rw [Nat.add_comm (i+1) q] at e
  simp only [iterate_add_apply (quad c) q (i+1)] at e
  have j := congrArg norm (e.unique u)
  simp only [norm_mul,Complex.norm_two,A,mul_zero,add_zero] at j
  rw [Nat.add_comm (i+1) q,iterate_add_apply,slope,slope,j]
  ring

public lemma lower (a : Step L ε i (i+1+q)) (l : i+1+q < n) (e : 3*ε ≤ slope L i) :
    ‖(quad c)^[i+1+q] w‖ ≤
      2*‖(quad c)^[i] w‖^2*‖deriv ((quad c)^[q]) ((quad c)^[i+1] w)‖ := by
  have v : slope L i ≤ slope L (i+1+q) := by linarith only [e,(abs_le.mp a.ratio).2]
  apply le_of_mul_le_mul_right _ (show 0 < slope L i by linarith only [e,h.error])
  apply (mul_le_mul_of_nonneg_left v (norm_nonneg _)).trans
  rw [h.chain l]
  exact le_of_eq (by ring)

end Window

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling

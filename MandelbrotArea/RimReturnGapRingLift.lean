module

public import MandelbrotArea.RimReturnGapRingExtract
public import MandelbrotArea.RescaleExpansion
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# Koebe lifting of a whole annulus across the first tiny return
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

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}
namespace RootRing
open Rescaling Rescaling.Span
variable {θ σ μ δ B₀ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma estimate (h : Rescaling.Branch c n q B d) (m : 8*dist x c < B*d) :
    ‖(quad c)^[q] x‖ ≤ 2*dist x c*‖dyn c q‖ + ‖critical q c‖ := by
  have t := (physical_growth ((iterate_entire c q).mono (subset_univ _)) h.univalent m).1
  rw [(state c c q).2.deriv,← critical_eq] at t
  have e := dist_triangle ((quad c)^[q] x) (critical q c) 0
  rw [dist_zero_right,dist_zero_right] at e
  exact e.trans (add_le_add_left t _)

public lemma forward (h : Rescaling.Branch c n q B d)
    (a : d = sqsize c c i) (g : i+1+q = j) :
    ‖critical j c‖ ≤ 3*d*‖dyn c q‖ := by
  have t : dist (critical (i+1) c) c = d := by
    rw [a,critical_eq,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow,sqsize]
  have e := estimate h (x:=critical (i+1) c) (by
    linarith only [t,h.positive,mul_le_mul_of_nonneg_right h.large h.positive.le])
  rw [t,critical_eq,← iterate_add_apply,Nat.add_comm,g,← critical_eq] at e
  linarith only [e,h.offset,mul_le_mul_of_nonneg_right h.large (norm_nonneg (critical q c)),
    norm_nonneg (critical q c)]

public theorem lift (h : Rescaling.Branch c n q (128*K) d) (s : NoShort c n)
    (a : d = sqsize c c i) (g : i+1+q = j) (t : 1 ≤ K)
    (u : ‖critical j c‖ ≤ K*‖z‖) (v : ‖z‖ ≤ K*‖critical j c‖) :
    ∃ x, (quad c)^[q] x = z ∧ d ≤ 128*K*dist x c ∧ dist x c ≤ 128*K*d := by
  have p := h.positive
  have k := one_pos.trans_le t
  have D := norm_pos_iff.mpr (s.weaken h.short.le).nonzero
  have L : ‖critical q c‖ ≤ d*‖dyn c q‖ := by
    linarith only [h.offset,mul_le_mul_of_nonneg_right h.large (norm_nonneg (critical q c)),
      norm_nonneg (critical q c)]
  have U : z ∈ ball ((quad c)^[q] c) ((128*K*d)*‖deriv ((quad c)^[q]) c‖/4) := by
    rw [mem_ball,(state c c q).2.deriv,← critical_eq]
    change _ < 128*K*d*‖dyn c q‖/4
    linarith only [dist_le_norm_add_norm z (critical q c),L,v,
      mul_le_mul_of_nonneg_left (forward h a g) k.le,
      mul_le_mul_of_nonneg_right t (mul_pos p D).le,mul_pos p D]
  obtain ⟨x,e,rfl⟩ := koebe_quarter' ((iterate_entire c q).mono (subset_univ _)) h.univalent U
  refine ⟨x,rfl,le_of_not_gt fun w ↦ ?_,(mem_ball.mp e).le⟩
  have V := estimate h (x:=x) (by
    linarith only [w,mul_le_mul_of_nonneg_right h.large (dist_nonneg (x:=x) (y:=c)),
      mul_le_mul_of_nonneg_right h.large p.le,p])
  linarith only [mul_le_mul_of_nonneg_left V k.le,mul_lt_mul_of_pos_right w D,
    h.offset,h.across a g,u,mul_pos p D]

end RootRing
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

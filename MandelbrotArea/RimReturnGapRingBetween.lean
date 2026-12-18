module

public import MandelbrotArea.RimReturnGapRingProduct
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
# Distortion before the next transition in a long critical branch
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

public theorem distortion (h : Rescaling.Branch c n q B d)
    (l : m < q) (v : dist x c = d) :
    B*dist ((quad c)^[m] x) (critical m c) ≤ 8*‖critical m c‖ := by
  have t := h.positive
  have b := h.large
  have o : 0 < B := by linarith only [b]
  have a := (iterate_entire c m).mono (subset_univ (ball c (B*d)))
  have U : InjOn ((quad c)^[m]) (ball c (B*d)) := by
    have w := h.univalent
    obtain ⟨r,w'⟩ := Nat.exists_eq_add_of_le l.le
    rw [w',Nat.add_comm,iterate_add] at w
    exact w.of_comp
  have X : B*d*‖deriv ((quad c)^[m]) c‖/4 ≤ ‖(quad c)^[m] c‖ := by
    by_contra! e
    obtain ⟨y,z,r⟩ := koebe_quarter' a U
      (show (0:ℂ) ∈ ball ((quad c)^[m] c) _ by rwa [mem_ball,dist_zero_left])
    exact h.early_free l z r
  have Y := (physical_growth a U (z:=x) (by
    linarith only [v,t,mul_le_mul_of_nonneg_right b t.le])).1
  rw [critical_eq]
  rw [v] at Y
  linarith only [X,mul_le_mul_of_nonneg_left Y o.le]

public lemma between (h : Jump c c k B i j) (s : NoShort c k)
    (l : i < m) (u : m < j) :
    B*sqsize c c i ≤ 512*sqsize c c m := by
  have g : m-(i+1) < Rescaling.gap i j := by unfold Rescaling.gap;omega
  have e := distortion h.scale g (x:=critical (i+1) c) (by
    rw [critical_eq,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow,sqsize])
  rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l,← critical_eq] at e
  have Y : ‖critical (m-(i+1)) c‖ ≤ 2*‖critical m c‖ := by
    have z := dist_triangle_left (critical (m-(i+1)) c) 0 (critical m c)
    rw [dist_zero_right,dist_zero_right] at z
    linarith only [z,e,mul_le_mul_of_nonneg_right h.scale.large
      (dist_nonneg (x:=critical m c) (y:=critical (m-(i+1)) c)),norm_nonneg (critical m c)]
  rw [show sqsize c c m = ‖critical m c‖^2 by rw [sqsize,critical_eq]]
  linarith only [h.scale.earlier s g,pow_le_pow_left₀ (norm_nonneg _) Y 2]

end RootRing
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

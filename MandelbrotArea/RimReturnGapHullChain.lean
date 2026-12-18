module

public import MandelbrotArea.RimReturnGapTubeQuiet
import Mathlib.Analysis.Complex.Schwarz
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
# Transferring upper bounds along a connected set away from zero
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
namespace PhaseHull
open Rescaling Rescaling.Span Rescaling.Growth Preimages PhaseTube Envelope
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma cross (u : IsPreconnected S) (m : a ∈ S) (l : x ∈ S) (q : 0 < δ) :
    Growth.Crossing S δ a x := by
  intro P e f
  have v (y : ℂ) (w : y ∈ S) : ∀ᶠ z in 𝓝[S] y, (P y → P z) ∧ (P z → P y) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y q),self_mem_nhdsWithin]
      with z g r
    exact ⟨f y w z r (by rw [dist_comm]; exact (mem_ball.mp g).le),f z r y w (mem_ball.mp g).le⟩
  exact u.induction₂' (fun y z ↦ P y → P z) v (fun _ _ _ _ _ _ s t ↦ t ∘ s) m l e

public theorem transfer (T : ℝ) (q : 0 < ε) (p : 0 < M₀) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Set ℂ} {a x c : ℂ} {f : ℂ → ℂ} {r : ℝ},
      0 < r → IsPreconnected S → a ∈ S → x ∈ S → S ⊆ closedBall c (T*r^2) →
      AnalyticOnNhd ℂ f univ →
      (∀ z ∈ S, ∀ y ∈ ball z (2*(ε*r^2)), r < M₀*‖f y‖) →
      ‖f a‖ ≤ B*r → ‖f x‖ ≤ C*r := by
  obtain ⟨m,v⟩ := capacity (2*T) q
  let L := Real.exp (3^(2*m+1) * Real.log (M₀*B))
  refine ⟨L/M₀,div_pos (Real.exp_pos _) p,?_⟩
  intro S a x c f r h k o l U F w b
  let W (z : ℂ) := Real.log (M₀/r*‖f z‖)
  have R (z) (e : z ∈ S) (y) (i : y ∈ ball z (2*(ε*r^2))) : 1 < M₀/r*‖f y‖ := by
    rw [div_mul_eq_mul_div,one_lt_div h];exact w _ e _ i
  have J (z) (e : z ∈ S) : 1 < M₀/r*‖f z‖ := R _ e _ (mem_ball_self (by positivity))
  have Q : M₀/r*‖f a‖ ≤ M₀*B := by
    rw [div_mul_eq_mul_div,div_le_iff₀ h,mul_assoc];exact mul_le_mul_of_nonneg_left b p.le
  have Z : 0 < Real.log (M₀*B) := Real.log_pos ((J _ o).trans_le Q)
  have V (z) (e : z ∈ S) : dist z a ≤ 2*T*r^2 := by
    linarith only [mem_closedBall.mp (U e),mem_closedBall.mp (U o),dist_triangle_right z a c]
  have D : M₀/r*‖f x‖ ≤ L := by
    rw [← Real.log_le_log_iff (one_pos.trans (J _ l)) (Real.exp_pos _),Real.log_exp]
    apply Growth.propagate (P:=fun i z ↦ W z ≤ 3^i * Real.log (M₀*B))
      v (by positivity) V (cross k o l (by positivity))
    · rw [pow_zero,one_mul];exact Real.log_le_log (one_pos.trans (J _ o)) Q
    · intro i z j
      exact j.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) Z.le)
    intro i z j y _ d P
    have A := PhaseFlat.logarithm (div_pos p h) (by positivity : 0 < 2*(ε*r^2))
      (show y ∈ ball z (2*(ε*r^2)) by rw [mem_ball,dist_comm];linarith only [d,mul_pos q (sq_pos_of_pos h)])
      (T:=1) (by linarith only [d]) (F.mono (subset_univ _)) (R _ j)
    change W y ≤ (1+2*1)*W z at A
    rw [pow_succ];linarith only [A,P]
  rw [div_mul_eq_mul_div,div_le_iff₀ h] at D
  rw [div_mul_eq_mul_div,le_div_iff₀' p]
  exact D

end PhaseHull
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

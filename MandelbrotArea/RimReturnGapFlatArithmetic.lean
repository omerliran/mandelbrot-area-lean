module

public import MandelbrotArea.RimReturnGapRingPassage
public import MandelbrotArea.BranchHarnack
public import MandelbrotArea.RamifiedHarmonic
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
# Harnack interpolation with a logarithmic majorant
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
namespace PhaseFlat
open Rescaling Rescaling.Span RootRing SignCross
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma ceiling (k : 1 < K) (b : 0 < B) (t : 0 < h)
    (w : h + 2*Real.log d ≤ Real.log A)
    (y : Real.log (B*h) - Real.log d ≤ K*(Real.log (B*h) - Real.log ε)) :
    h ≤ 2*Real.log A+4*(K-1)*Real.log (B*(4*K))-4*K*Real.log ε := by
  have p := one_pos.trans k
  have v : 0 < 4*K := by positivity
  have g := Real.log_le_sub_one_of_pos (div_pos t v)
  rw [Real.log_div t.ne' v.ne'] at g
  rw [Real.log_mul b.ne' t.ne'] at y
  rw [Real.log_mul b.ne' v.ne']
  have G : 4*K*(Real.log h - Real.log (4*K)) ≤ h := by
    linarith only [mul_le_mul_of_nonneg_left g v.le,v,mul_div_cancel₀ h v.ne']
  have M : 4*(K-1)*(Real.log h - Real.log (4*K)) ≤ h := by
    rcases le_total (Real.log h) (Real.log (4*K)) with e|e
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith only [k]) (sub_nonpos.mpr e)).trans t.le
    linarith only [G,e]
  linarith only [w,y,M]

public lemma logarithm (b : 0 < B) (p : 0 < R) (m : z ∈ ball c R)
    (t : dist c z ≤ T*(R-dist c z)) (h : AnalyticOnNhd ℂ f (ball c R))
    (d : ∀ x ∈ ball c R, 1 < B*‖f x‖) :
    Real.log (B*‖f z‖) ≤ (1+2*T)*Real.log (B*‖f c‖) := by
  have u := d _ (mem_ball_self p)
  have e := Contacts.harnack p b u h (fun _ v ↦ (d _ v).le) le_rfl m t
  rw [add_mul,one_mul,mul_comm (2*T),← mul_assoc,← Real.log_exp (Real.log (B*‖f c‖)*2*T),
    ← Real.log_mul (one_pos.trans u).ne' (Real.exp_pos _).ne']
  apply Real.log_le_log (one_pos.trans (d _ m))
  rw [mul_assoc]
  rw [mul_comm (Real.log _) 2]
  exact (mul_le_mul_of_nonneg_left e b.le).trans_eq (by ring)

end PhaseFlat
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

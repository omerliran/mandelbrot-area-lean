module

public import MandelbrotArea.SurgeryDoubleUniform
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
# An absolute bound on the normalized spatial derivative
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Double

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture

open Shield

variable {T α : ℝ}


public theorem witness (a : ReturnJet.Phase c p n) (h : 1/2 ≤ ‖mulAt c p (n+1)‖)
    (t : 8 ≤ k*(1-‖mulAt c p (n+1)‖)) :
    ∃ y w, Witness c y w ((n+1)*(4*k)) ((n+1)*k) ((n+1)*k)
      (2*Real.exp constant) (4*constant^2) := by
  obtain ⟨g,U,d⟩ := large a
  obtain ⟨y,w,i,l,o,v,p₀,r,q,e⟩ := uniform a h (k:=k) (by linarith only [t])
  obtain ⟨u,s,_⟩ := Depth.range (pow_nonneg (norm_nonneg _) k) (Depth.power (norm_nonneg _) t)
  rw [← pow_mul,mul_comm k] at u s
  obtain ⟨x,z⟩ := relative d h s o
  have b := Real.exp_pos constant
  have f := pos_of_mul_pos_right (p₀.trans_le q) b.le
  have J : (n+1)*(4*k)+(n+1)*k = (n+1)*(5*k) := by ring
  refine ⟨y,w,⟨i,l,o⟩,v,dist_pos.mp f,?_,?_,?_⟩
  · intro v₀ a₀ b₀
    have g := (relative d h u o).2
    have Q := (relative d h u b₀).1
    linarith only [g,r _ _ b₀,mul_le_mul_of_nonneg_left Q (sq_nonneg constant)]
  · rw [J,dist_comm ((quad c)^[(n+1)*(5*k)] 0) y]
    linarith only [z,q]
  rw [J,dist_comm ((quad c)^[(n+1)*(5*k)] 0) y]
  linarith only [e,mul_le_mul_of_nonneg_left x b.le]

public lemma price_bound :
    Shield.price (2*Real.exp constant) (4*constant^2) < 10^300 := by
  have k := Real.exp_pos constant
  have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  have t := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have j : Real.log (3*(2*Real.exp constant)^2)+12 ≤ 16+2*constant := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
      Real.log_mul (by norm_num) k.ne',Real.log_exp]
    push_cast
    linarith only [b,t]
  refine (mul_le_mul_of_nonneg_left j
    (by positivity : 0 ≤ 1056*(3*(4*constant^2)^2))).trans_lt ?_
  unfold constant
  rw [show 300 = (50:ℕ)*6 by decide,pow_mul]
  norm_num

public lemma log_bound : Real.log ((10:ℝ)^300) ≤ 2700 := by
  rw [Real.log_pow]
  push_cast
  linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)]

end Double

end
end MandelbrotArea.Periods.Surgery

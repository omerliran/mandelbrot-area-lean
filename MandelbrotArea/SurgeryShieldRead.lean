module

public import MandelbrotArea.SurgeryShieldUniform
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
# Multiplier recovery from the normalized slope for any precritical mark
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Shield

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture


public theorem read_phase (d : ReturnJet.Phase c p n) (l : 1/2 ≤ ‖mulAt c p (n+1)‖)
    (v : 8 ≤ k*(1-‖mulAt c p (n+1)‖)) (a : (quad c)^[j] (f c) = 0) :
    let x := ‖mulAt c p (n+1)‖^k
    let y := ‖response ((n+1)*(4*k)) ((n+1)*k) f c‖
    x ≤ 8*y ∧ y ≤ 8*x := by
  obtain ⟨g,U,b⟩ := large d
  have t := pow_nonneg (norm_nonneg (mulAt c p (n+1))) k
  obtain ⟨u,q,r⟩ := Depth.range t (Depth.power (norm_nonneg _) v)
  rw [← pow_mul,mul_comm k] at u q r
  obtain ⟨h,j⟩ := relative b l u a
  obtain ⟨m,p₀⟩ := relative b l q a
  have e := Capture.phase d (i:=4*k) (by linarith only [u]) k
  have s := norm_sub_norm_le (Capture.derivative c ((n+1)*(4*k)) ((n+1)*k))
    (mulAt c p (n+1)^k)
  have z := norm_sub_norm_le (mulAt c p (n+1)^k)
    (Capture.derivative c ((n+1)*(4*k)) ((n+1)*k))
  rw [norm_pow] at s
  rw [norm_sub_rev,norm_pow] at z
  have H : 0 < dist (f c) p := by linarith only [avoidance b l a,b.pos]
  have T : 0 < dist (f c) ((quad c)^[(n+1)*(5*k)] 0) := by linarith only [m,H]
  have w : ‖response ((n+1)*(4*k)) ((n+1)*k) f c‖ *
      dist (f c) ((quad c)^[(n+1)*(5*k)] 0) =
      1 * dist (f c) ((quad c)^[(n+1)*(4*k)] 0) *
      ‖Capture.derivative c ((n+1)*(4*k)) ((n+1)*k)‖ := by
    rw [norm_response,← Nat.mul_add,show 4*k+k = 5*k by omega,mark,mark,
      dist_comm _ (f c),dist_comm ((quad c)^[(n+1)*(5*k)] 0) (f c),div_mul_cancel₀ _ T.ne',
      one_mul,mul_comm]
  simpa only [one_mul] using Depth.ratio w (norm_nonneg _) zero_le_one H m p₀ h j t
    (by linarith only [e,r,z]) (by linarith only [e,r,s,t])

public lemma phase (G : ↑components) (w : ‖z‖ < 1) :
    ∃ p n, ReturnJet.Phase (Dirichlet.g G z) p n ∧
      mulAt (Dirichlet.g G z) p (n+1) = z ∧ period G = n+1 := by
  have v := mem_ball_zero_iff.mpr w
  let a := central G
  obtain ⟨h,e⟩ := (inverseBranch a).multiplier v
  obtain ⟨p,r,d,t⟩ := ReturnJet.critical_phase h
  refine ⟨p,Periods.index a,⟨NeutralCycle.layer_graph a v,r,d⟩,?_,?_⟩
  · change mulAt ((inverseBranch a).g z) p (Periods.index a+1) = z
    rw [t,mulAt,e]
  unfold a
  rw [Periods.index,central_spec,Nat.sub_add_cancel (period_pos G)]

public theorem read (G : ↑components) (w : ‖z‖ < 1) (l : 1/2 ≤ ‖z‖)
    (v : 8 ≤ k*(1-‖z‖)) (a : (quad (Dirichlet.g G z))^[j] (f (Dirichlet.g G z)) = 0) :
    |Real.log ‖response (period G*(4*k)) (period G*k) f (Dirichlet.g G z)‖ -
      k*Real.log ‖z‖| ≤ 7 := by
  obtain ⟨p,n,d,t,r⟩ := phase G w
  obtain ⟨x,y⟩ := read_phase d (by rwa [t]) (k:=k) (by rwa [t]) a
  rw [t] at x y
  have q : 0 < ‖z‖ := by linarith only [l]
  have o := pow_pos q k
  have g := pos_of_mul_pos_right (o.trans_le x) (by norm_num)
  have H := Real.log_le_log o x
  have J := Real.log_le_log g y
  rw [Real.log_mul (by norm_num) o.ne',Real.log_pow] at J
  rw [Real.log_pow,Real.log_mul (by norm_num) g.ne'] at H
  rw [r,abs_le]
  constructor <;> linarith only [H,J,Real.log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num)]

end Shield

end
end MandelbrotArea.Periods.Surgery

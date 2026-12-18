module

public import MandelbrotArea.SurgeryDoubleGeometry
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
# Doubling precritical depth improves both clearance and separation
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


public theorem advance (s : Step A T α) (d : Grid c p n A y w) (a : 0 < n)
    (v : (quad c)^[n] p = p) (l : 1-α ≤ ‖mulAt c p n‖) (u : ‖mulAt c p n‖ ≤ 1-α/2) :
    ∃ x b, Grid c p (2*n) T x b := by
  obtain ⟨x,i,r,h,_,t⟩ := Shield.nearest c p (2*n)
  have k := d.reach _ _ h
  have m : 0 < dist x p := pos_of_mul_pos_right (d.positive.trans_le k) (sq_nonneg _)
  have f (z) (e : z ∈ Punctures.zeros c (2*n)) : dist x p ≤ dist z p := by
    obtain ⟨j,u,i⟩ := e
    exact t z j u i
  have o (z) (e : z ∈ ball p (dist x p)) : z ∉ Punctures.zeros c (2*n) :=
    fun E ↦ (mem_ball.mp e).not_ge (f _ E)
  obtain ⟨M,P⟩ := stable s d v m k o u
  have J : y ∈ Punctures.zeros c (2*n) := by
    obtain ⟨j,b,q⟩ := d.first
    exact ⟨j,by omega,q⟩
  obtain ⟨z,j,Z⟩ := pair s d v l u
  obtain ⟨b,B,F,H⟩ := repoint s j (f y J) k
  refine ⟨x,b,⟨i,r,h⟩,?_,f,m,?_,F,H⟩
  · rcases B with e|e
    · rwa [e]
    rwa [e]
  intro z i h
  by_contra! e
  apply all_depths a M P _ i h
  exact mem_ball.mpr ((lt_div_iff₀' (pow_pos s.pos 2)).mpr e)

public lemma bounds (r : 0 < t) (l : t ≤ 1) (h : k*(1-t) ≤ 1/2) :
    1-k*(1-t) ≤ t^k ∧ t^k ≤ 1-k*(1-t)/2 := by
  have d := one_add_mul_le_pow (show -2 ≤ t-1 by linarith only [r]) k
  rw [add_sub_cancel] at d
  refine ⟨by linarith only [d],?_⟩
  have e := one_add_mul_le_pow (show -2 ≤ 1-t by linarith only [l]) k
  have m : (1+(1-t))*t ≤ 1 := by linarith only [sq_nonneg (1-t)]
  have y := mul_le_mul_of_nonneg_right e (pow_pos r k).le
  rw [← mul_pow] at y
  have w := y.trans (pow_le_one₀ (mul_nonneg (by linarith only [l]) r.le) m)
  let x := (k:ℝ)*(1-t)
  have p : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr l)
  apply le_of_mul_le_mul_left _ (show 0 < 1+x by positivity)
  change (1+x)*t^k ≤ (1+x)*(1-x/2)
  change (1+x)*t^k ≤ 1 at w
  linarith only [w,mul_nonneg p (show 0 ≤ 1-x by unfold x; linarith only [h])]

end Double

end
end MandelbrotArea.Periods.Surgery

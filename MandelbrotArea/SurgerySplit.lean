module

public import MandelbrotArea.SurgeryGate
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
# Derivative control on full returns implies control on arbitrary tails
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Tower

open Envelope

variable {q : ℕ} {W : Set ℂ}

public lemma through (x : ℂ) (j i : ℕ) :
    point x (point x 0 j) (i+1) = critical (j+i) x := by
  rw [point,point,← iterate_add_apply,show i+1+j=j+i+1 by omega,zero_start]

public lemma drop_prefix (l : j+k ≤ n) (x : ℂ) :
    tail n j x = product x j k * tail n (j+k) x := by
  induction k with
  | zero => simp [product]
  | succ k ih =>
    rw [← Nat.add_assoc,ih (by omega),Detector.tail_step (by omega : j+k < n),product]
    ring

public lemma Gate.product_lower (buf : Gate c q U δ) (t : x ∈ ball c δ)
    (v : point x 0 j ∈ thickening δ (filled ((quad c)^[q]) U)) (l : k < q) :
    δ^k ≤ ‖product x j k‖ := by
  induction k with
  | zero => simp [product]
  | succ k ih =>
    have h := buf.avoid _ (Nat.succ_pos k) l x t _ v
    rw [through] at h
    rw [product,norm_mul,norm_mul,Complex.norm_two,pow_succ']
    exact mul_le_mul (by linarith [buf.pos]) (ih (by omega))
      (pow_nonneg buf.pos.le _) (by positivity)

/-- Only the return times and derivatives of full blocks are tested. -/
public structure Frame (c : ℂ) (q : ℕ) (U : Set ℂ) (δ : ℝ) (x : ℂ) (m : ℕ) (B : ℝ) : Prop where
  near : x ∈ ball c δ
  orbit : ∀ i ≤ m, point x 0 (i*q) ∈ thickening δ (filled ((quad c)^[q]) U)
  slope : ∀ i ≤ m, ‖tail (m*q) (i*q) x‖ ≤ B

public lemma Frame.region (e : Frame c q U δ x m B) (buf : Gate c q U δ) :
    x ∈ tailRegion (m*q) (B/δ^q) := by
  intro j l
  have p := buf.period_pos'
  have a : j/q*q+j%q=j := by rw [add_comm,mul_comm (j/q),Nat.mod_add_div]
  have v := blocks_le q j
  have r := Nat.le_of_mul_le_mul_right (v.trans l) p
  have f := e.slope _ r
  have k := Nat.mod_lt j p
  have d := buf.product_lower e.near (e.orbit _ r) k
  have w := (pow_le_pow_of_le_one buf.pos.le buf.small k.le).trans d
  have z := drop_prefix (show j/q*q+j%q ≤ m*q by omega) x
  rw [a] at z
  rw [z,norm_mul] at f
  rw [le_div_iff₀' (pow_pos buf.pos _)]
  exact (mul_le_mul_of_nonneg_right w (norm_nonneg _)).trans f

public lemma Frame.source (e : Frame c q U δ x m B) (buf : Gate c q U δ) (l : i ≤ m) :
    point x 0 (i*q) ∈ U := buf.stays (e.orbit i l)

public lemma Frame.of_tracks (a : Level c q U W) (h : tracks c x n δ)
    (l : m*q ≤ n) (b : x ∈ tailRegion (m*q) B) : Frame c q U δ x m B := by
  refine ⟨?_,fun i v ↦ ?_,fun i v ↦ b _ (Nat.mul_le_mul_right _ v)⟩
  · simpa only [mem_ball,point,zero_start,critical,id_eq] using h (0+1) (Nat.succ_le_succ (Nat.zero_le n))
  exact mem_thickening_iff.mpr ⟨_,a.multiple i,h _ (((Nat.mul_le_mul_right q v).trans l).trans
    (Nat.le_succ n))⟩

end Tower

end
end MandelbrotArea.Periods.Surgery

module

public import MandelbrotArea.ReturnWidthMain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Comparing periods over arbitrarily many inverse steps
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {m n k u : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {r s : ℝ} {b : Sizes}
  {G : ℕ → ℂ → ℂ} {P : ℂ ≃ₜ ℂ} {S T : Layout (Fin (m+1))}

/-- A physical period is intrinsic to the exterior and selected disk. -/
public theorem AtStage.same (a : AtStage S x ψ φ s G k u)
    (t : AtStage T x ψ φ s G k u) (i : Fin (m+1)) :
    S.width i ≤ T.width i := by
  have p : Approaches (T.strip i) (S.island i) := by
    rw [a.2,← t.2]
    exact T.approaches i
  have w : MapsTo (T.strip i) (band 1) S.region := by
    rw [a.1,← t.1]
    exact T.strip_in i
  simpa using p.width zero_lt_one (T.strip_reg i) w (T.width_pos i)
    (fun _ h => (T.turn i).project_step T.cover h)

/-- Iterate without choosing any compatible system of coverings.
Only visits to residue zero contribute a factor of two. -/
public theorem AtStage.transfer {l : ℕ} (a : AtStage S x ψ φ s G k (u+l))
    (t : AtStage T x ψ φ s G k u) (d : MarkedBlock r b m n x ψ φ s G k P)
    (b₀ : 2 ≤ m) (w : u+l ≤ 8*(m+1)) (i : Fin (m+1)) :
    S.width i ≤ 2 ^ (turns m i.val l) *
      T.width ⟨(i.val+l)%(m+1),Nat.mod_lt _ (Nat.succ_pos m)⟩ := by
  induction l generalizing S i with
  | zero =>
    have x₀ : (⟨(i.val+0)%(m+1),Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m+1)) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [turns_zero (Nat.le_of_lt_succ i.isLt),pow_zero,one_mul,x₀]
    exact a.same t i
  | succ l ih =>
    obtain ⟨B,v,-⟩ := stage_exists d.block b₀ (u := u+l) (by omega)
    let j : Fin (m+1) := ⟨(i.val+1)%(m+1),Nat.mod_lt _ (Nat.succ_pos m)⟩
    have e : (j.val+l)%(m+1) = (i.val+l.succ)%(m+1) := by
      change ((i.val+1)%(m+1)+l)%(m+1) = _
      rw [Nat.mod_add_mod,show i.val+1+l = i.val+l.succ by omega]
    have h := ih v (by omega) j
    have e₀ : (⟨(j.val+l)%(m+1),Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m+1)) =
        ⟨(i.val+l.succ)%(m+1),Nat.mod_lt _ (Nat.succ_pos m)⟩ := Fin.ext e
    rw [e₀] at h
    have q := a.previous v d w i
    apply q.trans
    refine (mul_le_mul_of_nonneg_left h (by split <;> norm_num)).trans ?_
    rw [turns_step (Nat.le_of_lt_succ i.isLt) d.pos,pow_add,← mul_assoc]
    change _ * 2 ^ (turns m j.val l) * _ ≤ (2 ^ (turns m j.val l) * _) * _
    rw [mul_comm _ (2 ^ (turns m j.val l) : ℝ)]
    split <;> simp

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface

module

public import MandelbrotArea.SurgeryHalfProductForce
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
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
# The combined length is strictly less than half the time
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace HalfProduct

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath

public theorem latest (c : ℂ) (n : ℕ) (v : 0 < d) (K B : ℝ) (t : 1 ≤ T) (w : 2 ≤ H) :
    ∃ m ≤ n, Eligible c m d K H T B ∧ ∀ i ≤ n, Eligible c i d K H T B → i ≤ m := by
  let L := (Finset.range (n+1)).filter fun i ↦ Eligible c i d K H T B
  obtain ⟨i,h,r,_⟩ := ResidualProduct.descend v (one_pos.trans_le t) w c n
  have e : L.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Or.inl r⟩⟩
  obtain ⟨u,g⟩ := Finset.mem_filter.mp (L.max'_mem e)
  exact ⟨_,Nat.le_of_lt_succ (Finset.mem_range.mp u),g,
    fun _ l k ↦ L.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),k⟩)⟩

public theorem tighten (s : c ∉ attracting) (k : 1 ≤ K) (v : 0 < d)
    (b : ResidualProduct.Budget c n K d) (t : 1 ≤ T) (u : 1 ≤ B) (w : 2 ≤ H)
    (a : 1 ≤ A) (z : ∀ i ≤ n, Eligible c i d K H T B → i ≤ m)
    (l : i+j+m < n) (r : Record c i d H T)
    (e : dist (critical i c) (critical n c) ≤ C*(d*‖dyn c n‖))
    (y : fee T K B*A*K*(‖critical j c‖^2*‖dyn c i‖) < d*‖dyn c n‖) :
    ∃ i j, 2*(i+j)+1 < n ∧ i+j+m < n ∧
      dist (critical i c) (critical n c) ≤ (C+1)*(d*‖dyn c n‖) ∧
      A*K*(‖critical j c‖^2*‖dyn c i‖) < d*‖dyn c n‖ := by
  have q := z i (by omega) (Or.inl r)
  have o := one_pos.trans_le a
  have U := one_pos.trans_le k
  have X := one_pos.trans_le u
  have P := norm_pos_iff.mpr (no_short_of_out s n).nonzero
  have J : A*K*(B*(‖critical j c‖^2*‖dyn c i‖)) < d*‖dyn c n‖ := by
    unfold fee at y
    linarith only [y,show 0 ≤ cost T K^2*A*K*(‖critical j c‖^2*‖dyn c i‖) by positivity]
  by_cases h : Wide c i j B
  · obtain ⟨g,L,R,Q,Y⟩ := shrink s k v b (by omega : j ≤ n) t w
    have Z := z (i+(g+1)) (by omega) (Or.inr ⟨g,i,j,rfl,R,Q,Y,h⟩)
    refine ⟨i,g,by omega,by omega,by linarith only [e,mul_pos v P],?_⟩
    unfold fee at y
    linarith only [y,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) Q 2)
      (show 0 ≤ A*K*‖dyn c i‖ by positivity),
      show 0 ≤ B*A*K*‖critical j c‖^2*‖dyn c i‖ by positivity]
  unfold Wide Allowed at h
  push Not at h
  obtain ⟨x,g,L,R,Q⟩ := h
  have I := lt_of_le_of_lt (le_mul_of_one_le_left
    (by positivity : 0 ≤ B*(‖critical j c‖^2*‖dyn c i‖))
    (one_le_mul_of_one_le_of_one_le a k)) J
  refine ⟨x,g,by omega,by omega,?_,(mul_lt_mul_of_pos_left Q (mul_pos o U)).trans J⟩
  linarith only [dist_triangle (critical x c) (critical i c) (critical n c),e,R,I]

end HalfProduct

end
end MandelbrotArea.Periods.Surgery

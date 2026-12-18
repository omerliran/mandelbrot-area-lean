module

public import MandelbrotArea.RescalePowerOmission
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Bounds on rescaled return samples that omit zero
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Powers
variable {C U₀ : ℝ}

public lemma margin (v : 0 < δ) (t : (1+δ)^2 ≤ 1+γ)
    (q : (1+γ)*dist a c ≤ R) : (1+δ)*dist a c ≤ R/(1+δ) := by
  rw [le_div_iff₀' (by positivity : 0 < 1+δ),← mul_assoc,← sq]
  exact (mul_le_mul_of_nonneg_right t dist_nonneg).trans q

public lemma inside (v : 0 < δ) (u : a ∈ ball c (R/(1+δ))) : (1+δ)*dist a c ≤ R :=
  (lt_div_iff₀' (by positivity : 0 < 1+δ)).mp (mem_ball.mp u) |>.le

public theorem sampling (j : ℕ) (p : 1 ≤ A) (v : 0 < δ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 1 ≤ B ∧
      ∀ {c : ℂ}, c ∉ attracting → ¬Ample c → ∀ᶠ n in atTop,
        Contacts.Deep c n B → ‖dyn c (n+1)‖ ≤ A →
        ∀ a ∈ ball c (proximity c n/(1+δ)),
        sample n j a ≠ 0 ∧ ‖sample n j a‖ ≤ T ∧
        ‖sample n j a-critical j (model n a)‖ ≤ ε := by
  obtain ⟨L,l,G⟩ := on_inner p v
  obtain ⟨Q,T,b,w,F⟩ := sample_bound j l
  obtain ⟨U,g,X⟩ := barrier (j+1) p v
  refine ⟨T*L,one_le_mul_of_one_le_of_one_le w l,?_⟩
  intro ε e
  obtain ⟨K,k,Y⟩ := approximate j l e
  obtain ⟨B,z,V⟩ := G (max Q K) (b.trans (le_max_left _ _))
  refine ⟨max U B,g.trans (le_max_left _ _),?_⟩
  intro c s f
  filter_upwards [X s f] with n x
  intro h u a r
  have q := inside v r
  obtain ⟨o,I,J⟩ := V s (weaker h (le_max_right _ _)) u q
  have W := (F o (weaker I (le_max_left _ _)) J).2
  refine ⟨?_,W,Y o (weaker I (le_max_right _ _)) J⟩
  have i : index n j < (j+1)*(n+1) := by rw [← index_succ];omega
  have n₀ : dyn a n ≠ 0 := dyn_before_return (fun i y ↦
    gap_clear c n a (inner (proximity_pos s _) v q) i (by omega))
  apply mul_ne_zero n₀
  intro d
  exact (x (weaker h (le_max_left _ _)) u a _ i d).not_ge q

end Powers

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling

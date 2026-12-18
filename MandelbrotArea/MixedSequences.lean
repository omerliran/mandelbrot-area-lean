module

public import MandelbrotArea.MixedBranches
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Coding nonreal infinitely renormalizable parameters

An infinite word specifies nested boxes with a unique common parameter.
At the first mismatch, a difference in model or in length separates the
two parameters. The resulting parameter satisfies the uniform component
inequality at every level.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Imaginary

namespace Symbol
variable {a b : Symbol} (V : GoodWindow) {c d : ℂ}

public lemma separate (e : a ≠ b) (p : c ∈ (a.child V).val.box)
    (q : d ∈ (b.child V).val.box) {m : ℕ} (h : a.count ≤ m) (k : b.count ≤ m) :
    ‖V.val.t‖ * (1/8^(m+2)) ≤ dist c d := by
  obtain ⟨s,rfl,r,_,t,_⟩ := a.coord V p
  obtain ⟨w,rfl,u,_,v,_⟩ := b.coord V q
  rw [Window.dist_param]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  by_cases f : a.direction = b.direction
  · rcases lt_or_gt_of_ne (fun x ↦ e (Symbol.ext f x)) with l|l
    · exact le_trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right h 2))) (t.separate v l)
    · rw [norm_sub_rev]
      exact le_trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right k 2))) (v.separate t l)
  · have L : 1/8^(m+2) ≤ (1:ℝ) := by
      rw [div_le_iff₀ (by positivity),one_mul]; exact one_le_pow₀ (by norm_num)
    linarith [target_gap f,norm_bridge a.target s b.target,norm_bridge s w b.target,
      norm_sub_rev a.target s]

end Symbol

public abbrev Word := ℕ → Symbol

@[expose] public def stage (v : Word) : ℕ → GoodWindow
  | 0 => ⟨Window.unit,Window.unit_good⟩
  | j+1 => (v j).child (stage v j)

@[expose] public def piece (v : Word) (j : ℕ) := (stage v j).val.box
@[expose] public def shadow (v : Word) := ⋂ j, piece v j

public lemma nonempty (v : Word) : (shadow v).Nonempty := by
  apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
  · intro j
    exact (v j).nested (stage v j)
  · exact fun j ↦ ⟨_,(stage v j).val.mem_box⟩
  · exact (stage v 0).val.compact_box
  · exact fun j ↦ (stage v j).val.compact_box.isClosed

public def parameter (v : Word) := Classical.choose (nonempty v)

public lemma mem (v : Word) (j : ℕ) : parameter v ∈ piece v j :=
  mem_iInter.mp (Classical.choose_spec (nonempty v)) j

@[expose] public def times (v : Word) (j : ℕ) := (stage v j).val.q

public theorem bands (v : Word) : Bands (parameter v) (times v) (fun j ↦ (v j).count) := by
  refine ⟨rfl,fun j ↦ (v j).periods (stage v j),fun j ↦ ?_⟩
  obtain ⟨_,_,_,_,_,h⟩ := (v j).coord (stage v j) (mem v (j+1))
  exact h

public theorem coverage (v : Word) :
    parameter v ∈ exceptional ∧ PrimitiveInfinite (parameter v) ∧ Ample (parameter v) :=
  (bands v).coverage

public theorem uniform (v : Word) : ∃ U : ℕ → ↑components, Injective U ∧
    ∀ j, period (U j) = times v j ∧ dist (parameter v) (central (U j)).val ^ 2 * π ≤
      40*volume.real (U j).val := (bands v).uniform

public theorem nonreal {v : Word} (p : (v 0).direction ≠ none) :
    49/50 ≤ |(parameter v).im| := by
  obtain ⟨z,e,_,t,_⟩ := (v 0).coord (stage v 0) (mem v 1)
  have u : parameter v = z := by simpa [stage,Window.unit,Window.param] using e
  have l : |(v 0).target.im| = 1 := by
    unfold Symbol.target
    split
    · contradiction
    · exact Axis.imaginary _
  have k := Complex.abs_im_le_norm (z-(v 0).target)
  rw [Complex.sub_im] at k
  rw [u]
  linarith [abs_sub_abs_le_abs_sub (v 0).target.im z.im,abs_sub_comm (v 0).target.im z.im,t p]

variable {v w : Word} {j : ℕ}

public lemma prefix_eq (h : ∀ i < j, v i = w i) : stage v j = stage w j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [stage,stage,h j (by omega),ih (fun i hi ↦ h i (by omega))]

public lemma diameter (h : ∀ i < j, v i = w i) :
    dist (parameter v) (parameter w) ≤ 6*‖(stage v j).val.t‖ := by
  have k := mem w j
  rw [piece,← prefix_eq h] at k
  have a := (stage v j).val.mem_scale (mem v j)
  have b := (stage v j).val.mem_scale k
  linarith [dist_triangle (parameter v) (stage v j).val.a (parameter w),
    dist_comm (stage v j).val.a (parameter w)]

public lemma separation (h : ∀ i < j, v i = w i) (e : v j ≠ w j)
    {m : ℕ} (l : (v j).count ≤ m) (k : (w j).count ≤ m) :
    ‖(stage v j).val.t‖ * (1/8^(m+2)) ≤ dist (parameter v) (parameter w) := by
  have a := mem w (j+1)
  rw [piece,stage,← prefix_eq h] at a
  exact Symbol.separate _ e (mem v (j+1)) a l k

public theorem injective : Injective parameter := by
  intro v w h
  funext j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_contra e
    have t := separation ih e (le_max_left _ _) (le_max_right _ _)
    rw [h,dist_self] at t
    exact t.not_gt (mul_pos (stage v j).val.pos_t (by positivity))

end Imaginary

end
end MandelbrotArea.Periods.Renorm

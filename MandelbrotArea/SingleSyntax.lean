module

public import MandelbrotArea.SingleCoordinates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A single layer of sines of polynomials
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

namespace Single

variable {a b c t x y u v w δ M L : ℝ} {i j k d m n e : ℕ}

variable {β : Type} [Fintype β]

open Expr

public lemma phase_syntax (e : ℕ) : Expr 0 (phase e) :=
  ((nat e).add one).mul (input.pow e)

public lemma follow_syntax (e : ℕ) : Expr 0 (follow e) :=
  (nat e).mul (input.pow (e+1))

public lemma ripple_syntax {F : ℝ → ℝ} (f : Expr 0 F) : Expr 1 (fun x ↦ ripple (F x)) :=
  (pi.mul f).sin

public lemma wave_syntax {F : ℝ → ℝ} (f : Expr 0 F) : Expr 1 (fun x ↦ wave (F x)) :=
  (f.mul (two.mul pi)).sin.scale

public lemma signal_syntax (e : ℕ) : Expr 1 (signal e) :=
  input.mul (wave_syntax (phase_syntax e))

public lemma value_syntax (e : ℕ) : Expr 1 (value e) :=
  (signal_syntax e).sub (wave_syntax (follow_syntax e))

public lemma toll_syntax (e : ℕ) : Expr 1 (toll e) :=
  ((((eight.mul input).add one).mul ((ripple_syntax (phase_syntax e)).pow 2)).add
    (eight.mul ((ripple_syntax (follow_syntax e)).pow 2))).add
      ((one.add ((((nat e).add one).mul (nat e)).mul ((input.add one).pow e))).mul
        ((ripple_syntax input).pow 2))

public lemma line_syntax (f : Formula (Option β)) : Expr 1 (line f) := by
  apply Formula.syntax_lower
  · rintro (_|i)
    · exact signal_syntax _
    exact value_syntax _
  rintro (_|i)
  · exact zero
  exact toll_syntax _

public lemma square_syntax {F : ℝ → ℝ} (p : Expr k F) : Expr k (fun t ↦ F (t^2)) := by
  induction p with
  | input => exact input.pow 2
  | nat n => exact nat n
  | pi => exact pi
  | scale _ ih => exact ih.scale
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b
  | sin _ a => exact a.sin

public theorem single_layer (f : Formula (Option β)) :
    Expr 1 (fun t ↦ line f (t^2)) := square_syntax (line_syntax f)

end Single

end
end MandelbrotArea.Sharp

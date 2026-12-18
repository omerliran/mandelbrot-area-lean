module

public import MandelbrotArea.SharpSyntax
public import MandelbrotArea.SharpPath
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The trajectory formula uses sine at nesting depth at most two
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

open PureZeta Explicit ArithmeticTerm LatticeTheta
variable {f : ℕ → ℕ} {S : ℝ}

namespace Expr
variable {a b c d t : ℝ → ℝ} {α : Type} {x : ℝ → α → ℝ}

public lemma ripple_of (v : Expr 1 a) : Expr 2 (fun u ↦ ripple (a u)) := (pi.mul v).sin

public lemma flat_of (v : Expr 1 a) : Expr 2 (fun u ↦ flat (a u)) :=
  v.promote.sub (v.mul (two.mul pi)).sin.scale

public lemma goal_of (p : Expr 1 a) (q : Expr 1 b) (h : Expr 1 t) :
    Expr 2 (fun u ↦ goal (a u) (b u) (t u)) :=
  ((p.flat_of).mul ((two.mul h.promote).sub
    (((p.flat_of.add q.flat_of).add one).mul (h.promote.pow 2)))).sub
    (eight.mul ((p.ripple_of.pow 2).add (q.ripple_of.pow 2)))

public lemma fault_of (p : Expr 1 a) (q : Expr 1 b) (r : Expr 1 c) (s : Expr 1 d) :
    Expr 2 (fun u ↦ fault (a u) (b u) (c u) (d u)) := by
  have e := (((p.add q).sub (r.mul s)).promote.pow 2).add (p.ripple_of.pow 2)
  have j := (e.add (q.ripple_of.pow 2)).add ((r.promote.pow 2).mul (s.ripple_of.pow 2))
  have l := j.add ((s.promote.pow 2).mul (r.ripple_of.pow 2))
  exact eight.mul (l.add ((r.ripple_of.pow 2).mul (s.ripple_of.pow 2)))

public lemma get_of (e : ∀ i, Expr 1 (fun u ↦ x u i)) (j : Atom α) :
    Expr 1 (fun u ↦ get (x u) j) := by
  cases j with
  | inl i => exact e i
  | inr n => exact nat n

public lemma loss_of (e : ∀ i, Expr 1 (fun u ↦ x u i)) (l : List (Gate α)) :
    Expr 2 (fun u ↦ loss (x u) l) := by
  induction l with
  | nil => simpa [loss] using (zero (k:=2))
  | cons g l ih =>
    simp only [loss,List.map_cons,List.sum_cons]
    exact (fault_of (get_of e g.a) (get_of e g.b) (get_of e g.c) (get_of e g.d)).add ih

end Expr

public theorem syntax_path (p : MapsRows f) : Expr 2 (path p) := by
  have e (i : Registers p) := (Expr.wave_one (Encodable.encode (some i))).pow 2
  exact Expr.weight.mul ((Expr.goal_of (e (pin p 1)) (e (pin p 2)) (Expr.wave_one
    (Encodable.encode (none : Option (Registers p))))).sub
    (Expr.loss_of (x := fun u i ↦ wave (Encodable.encode (some i)) u ^ 2) e (tests p)))

public theorem entire_path (p : MapsRows f) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ t : ℝ, G t = (path p t:ℂ) :=
  (syntax_path p).entire

end
end MandelbrotArea.Sharp

module

public import MandelbrotArea.SingleFormula
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial substitution preserves convergence and the sine depth
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

namespace Single

variable {a b c t x y u v w δ M L : ℝ} {i j k d m n e : ℕ}

variable {α : Type}
namespace Formula
variable {g h : α → ℝ}

variable {X R : ℕ → α → ℝ}

public lemma approx (a : ∀ i, Tendsto (fun n ↦ X n i) atTop (𝓝 (g i)))
    (b : ∀ i, Tendsto (fun n ↦ R n i) atTop (𝓝 0)) (f : Formula α) :
    Tendsto (fun n ↦ f.eval (X n)) atTop (𝓝 (f.eval g)) ∧
    Tendsto (fun n ↦ f.radius (X n) (R n)) atTop (𝓝 0) := by
  induction f with
  | var i => exact ⟨a i,b i⟩
  | const n => exact ⟨tendsto_const_nhds,tendsto_const_nhds⟩
  | add x y p q => exact ⟨p.1.add q.1,by simpa [radius] using p.2.add q.2⟩
  | sub x y p q => exact ⟨p.1.sub q.1,by simpa [radius] using p.2.add q.2⟩
  | mul x y p q =>
    refine ⟨p.1.mul q.1,?_⟩
    simpa [radius] using ((((p.1.pow 2).add_const 1).mul q.2).add
      (((q.1.pow 2).add_const 1).mul p.2)).add (p.2.mul q.2)

public lemma limit (a : ∀ i, Tendsto (fun n ↦ X n i) atTop (𝓝 (g i)))
    (b : ∀ i, Tendsto (fun n ↦ R n i) atTop (𝓝 0)) (f : Formula α) :
    Tendsto (fun n ↦ f.lower (X n) (R n)) atTop (𝓝 (f.eval g)) := by
  have p := approx a b f
  simpa [lower] using p.1.sub p.2

public lemma syntax_pair {G H : ℝ → α → ℝ}
    (a : ∀ i, Expr k (fun t ↦ G t i)) (b : ∀ i, Expr k (fun t ↦ H t i))
    (f : Formula α) : Expr k (fun t ↦ f.eval (G t)) ∧
      Expr k (fun t ↦ f.radius (G t) (H t)) := by
  induction f with
  | var i => exact ⟨a i,b i⟩
  | const n => exact ⟨Expr.nat n,Expr.zero⟩
  | add x y p q => exact ⟨p.1.add q.1,p.2.add q.2⟩
  | sub x y p q => exact ⟨p.1.sub q.1,p.2.add q.2⟩
  | mul x y p q =>
    exact ⟨p.1.mul q.1,((((p.1.pow 2).add Expr.one).mul q.2).add
      (((q.1.pow 2).add Expr.one).mul p.2)).add (p.2.mul q.2)⟩

public lemma syntax_lower {G H : ℝ → α → ℝ}
    (a : ∀ i, Expr k (fun t ↦ G t i)) (b : ∀ i, Expr k (fun t ↦ H t i))
    (f : Formula α) : Expr k (fun t ↦ f.lower (G t) (H t)) :=
  (syntax_pair a b f).1.sub (syntax_pair a b f).2

end Formula

end Single

end
end MandelbrotArea.Sharp

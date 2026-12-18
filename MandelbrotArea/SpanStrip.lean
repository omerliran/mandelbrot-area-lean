module

public import MandelbrotArea.SpanControl
public import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Propagating an inner disk estimate with the three lines theorem
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y v w t : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}

namespace Span
variable {i₀ j₀ m l k : ℕ} {u η δ θ τ ρ σ : ℝ}

open Complex.HadamardThreeLines

public lemma strip (p : 0 < r) (d : 0 < τ) (k : Real.exp τ * dist t c ≤ R)
    (l : dist t c ≤ 2*r) (a : AnalyticOnNhd ℂ f (closedBall c R))
    (h : ∀ x ∈ closedBall c R, ‖f x‖ ≤ A)
    (s : ∀ x ∈ closedBall c (r/4), ‖f x‖ ≤ B) :
    ‖f t‖ ≤ B^(1-8/(τ+8)) * A^(8/(τ+8)) := by
  let g (x : ℂ) := c + Complex.exp x * (t-c)
  have v (x : ℂ) : dist (g x) c = Real.exp x.re * dist t c := by
    unfold g
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_exp,dist_eq_norm]
  have u (x : ℂ) (w : x.re ≤ τ) : g x ∈ closedBall c R := by
    rw [mem_closedBall,v]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr w) dist_nonneg).trans k
  have b (x : ℂ) (w : x.re = -8) : g x ∈ closedBall c (r/4) := by
    rw [mem_closedBall,v,w,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith only [l,mul_le_mul_of_nonneg_right (Real.add_one_le_exp 8) p.le,p]
  have e : DiffContOnCl ℂ (f ∘ g) (verticalStrip (-8) τ) := by
    apply DifferentiableOn.diffContOnCl
    have m : closure (verticalStrip (-8) τ) ⊆ {x : ℂ | x.re ≤ τ} :=
      closure_minimal (fun _ t ↦ t.2.le) (isClosed_le Complex.continuous_re continuous_const)
    intro x t
    exact ((a _ (u x (m t))).differentiableAt.comp x (by unfold g; fun_prop :
      DifferentiableAt ℂ g x)).differentiableWithinAt
  have z : (0:ℂ) ∈ verticalClosedStrip (-8) τ :=
    ⟨by simp,by simpa using d.le⟩
  have o : BddAbove ((norm ∘ (f ∘ g)) '' verticalClosedStrip (-8) τ) := by
    refine ⟨A,?_⟩
    rintro _ ⟨x,m,rfl⟩
    exact h _ (u x m.2)
  have y := norm_le_interp_of_mem_verticalClosedStrip' (by linarith : -8 < τ) z e o
    (fun x m ↦ s _ (b x m)) (fun x m ↦ h _ (u x (le_of_eq m)))
  simpa [g,sub_neg_eq_add] using y

end Span

end
end MandelbrotArea.Periods.Ramified

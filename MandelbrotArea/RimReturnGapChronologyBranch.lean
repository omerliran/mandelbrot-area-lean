module

public import MandelbrotArea.RimReturnGapFoldTail
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# An univalent pullback with its target centered at the terminal value
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}
namespace Chronology
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

@[expose] public def terminal (c : ℂ) (n i : ℕ) (g : ℂ → ℂ) :=
  (quad c)^[n-i] ∘ g

public structure Strip (c : ℂ) (n i : ℕ) (R : ℝ) (g : ℂ → ℂ) : Prop
    extends Domain c n i R g where
  simple : InjOn (terminal c n i g) Renorm.disk

public lemma begin_strip (h : 0 < r) (c : ℂ) (n : ℕ) :
    ∃ g, Strip c n n (‖critical n c‖+r) g ∧ FoldScale.weight c n g = ‖dyn c n‖/r := by
  obtain ⟨g,U,V⟩ := FoldScale.start h c n
  refine ⟨g,⟨U,?_⟩,V⟩
  simpa [terminal] using U.inj

namespace Strip
variable (t : Strip c n i R g)
include t

public lemma final_ana : AnalyticOnNhd ℂ (terminal c n i g) Renorm.disk :=
  fun _ e ↦ (iterate_entire c (n-i) _ (mem_univ _)).comp (t.ana _ e)

public lemma final_value : terminal c n i g 0 = critical n c := by
  rw [terminal,comp_apply,t.base,critical_eq,← iterate_add_apply,Nat.sub_add_cancel t.before,
    ← critical_eq]

public lemma final_slope : ‖deriv (terminal c n i g) 0‖ * FoldScale.weight c i g = ‖dyn c n‖ := by
  have v := dyn_add c i (n-i)
  rw [Nat.sub_add_cancel t.before] at v
  rw [terminal,deriv_comp _ (iterate_entire c (n-i) _ (mem_univ _)).differentiableAt
    (t.ana _ Charts.center_mem).differentiableAt,t.base,v,norm_mul,norm_mul,FoldScale.weight]
  have p := t.positive
  field_simp

public lemma avoids (e : z ∈ Renorm.disk) (l : j < n-i) :
    (quad c)^[j] (g z) ≠ 0 := by
  intro m
  have u := t.simple.deriv_ne_zero isOpen_ball e (t.final_ana _ e)
  let f := terminal c n i g
  have y : f = (quad c)^[n-i-(j+1)] ∘ quad c ∘ ((quad c)^[j] ∘ g) := by
    ext w
    unfold f terminal
    simp only [comp_apply,← iterate_succ_apply',← iterate_add_apply,Nat.sub_add_cancel l]
  have v : DifferentiableAt ℂ ((quad c)^[j] ∘ g) z :=
    (iterate_entire c j _ (mem_univ _)).differentiableAt.comp z (t.ana _ e).differentiableAt
  apply u
  change deriv f z = 0
  rw [y,deriv_comp _ (iterate_entire c _ _ (mem_univ _)).differentiableAt
    ((quad_deriv _ _).differentiableAt.comp _ v),
    deriv_comp _ (quad_deriv _ _).differentiableAt v,(quad_deriv _ _).deriv,
    comp_apply,comp_apply,m,mul_zero,zero_mul,mul_zero]

end Strip

end Chronology
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

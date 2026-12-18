module

public import MandelbrotArea.RimReturnGapChronologyCut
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
# The pullback along a univalent disk which omits the critical value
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

namespace Strip
variable (t : Strip c n (i+1) R g)
include t

public lemma lift (p : Pointed φ) (j : InjOn φ Renorm.disk)
    (r : ∀ z ∈ Renorm.disk, g (φ z) ≠ c) :
    ∃ f, Strip c n i R f ∧
      FoldScale.weight c i f * ‖deriv φ 0‖ = FoldScale.weight c (i+1) g := by
  have H : AnalyticOnNhd ℂ (g ∘ φ) Renorm.disk :=
    fun _ e ↦ (t.ana _ (p.into e)).comp (p.ana _ e)
  have Q : (g ∘ φ) 0 = quad c (critical i c) := by
    rw [comp_apply,p.zero,t.toDomain.equation]
  obtain ⟨f,a,b,w⟩ := ReturnJet.root_chart H Q (fun _ m ↦ sub_ne_zero.mpr (r _ m))
  have u : InjOn f Renorm.disk := by
    intro x k y h e
    apply j k h
    apply t.inj (p.into k) (p.into h)
    exact (w _ k).symm.trans ((congrArg (quad c) e).trans (w _ h))
  have D := t.toDomain.lifted a b u p w
  refine ⟨f,⟨D,?_⟩,?_⟩
  · intro x k y h e
    apply j k h
    apply t.simple (p.into k) (p.into h)
    have l := t.before
    rw [terminal,comp_apply,comp_apply,show n-i = n-(i+1)+1 by omega,
      iterate_succ_apply,iterate_succ_apply,w _ k,w _ h] at e
    exact e
  have v := t.toDomain.step a b p w
  have h := t.positive
  have d := D.positive
  rw [FoldScale.weight,FoldScale.weight,Rescaling.critical_step]
  field_simp
  linarith only [congrArg (‖dyn c i‖*·) v]

public lemma skip (h : c ∉ g '' Renorm.disk) :
    ∃ f, Strip c n i R f ∧ FoldScale.weight c i f = FoldScale.weight c (i+1) g := by
  obtain ⟨f,y,v⟩ := t.lift (φ:=id) ⟨analyticOnNhd_id,mapsTo_id _,rfl⟩
    (fun _ _ _ _ e ↦ e) (fun _ m e ↦ h ⟨_,m,e⟩)
  exact ⟨f,y,by simpa using v⟩

public lemma cut (e : v ∈ Renorm.disk) (d : g v = c)
    (p : Bypass v φ) :
    ∃ f, Strip c n i R f ∧
      FoldScale.weight c i f * ‖deriv φ 0‖ = FoldScale.weight c (i+1) g :=
  t.lift p.toPointed p.inj (fun z m h ↦
    p.omits ⟨z,m,t.inj (p.into m) e (h.trans d.symm)⟩)

end Strip

end Chronology
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

module

public import MandelbrotArea.RimReturnPatch
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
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
# A section over the chosen chain of disks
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

namespace Shape

variable {U V W H P Q : Set ℂ}

public structure Section (U : Set ℂ) (F G : ℂ → ℂ) : Prop where
  ana : AnalyticOnNhd ℂ G U
  into : MapsTo G U disk
  zero : G 0 = 0
  back : ∀ z ∈ U, F (G z) = z

public lemma section_start (p : 0 < R) (w : U ⊆ ball 0 R) :
    ∃ F G, Projection 0 U F ∧ Section U F G ∧ ‖deriv F 0‖ ≤ R := by
  refine ⟨_,fun z ↦ z/(R:ℂ),Punctured.initial p w,⟨fun _ _ ↦ analyticAt_id.div_const,?_,
    zero_div _,?_⟩,?_⟩
  · intro z m
    rw [Renorm.disk,mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_lt_one p]
    exact mem_ball_zero_iff.mp (w m)
  · intro z _
    rw [zero_add,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne')]
  rw [(((hasDerivAt_id' (0:ℂ)).const_mul (R:ℂ)).const_add 0).deriv,
    mul_one,Complex.norm_real,Real.norm_of_nonneg p.le]

public lemma Section.step (h : Section U F G) (b : Patch U) (m : 0 ∈ U)
    (a : ‖u‖ < 1) (k : F (u^2) ∉ U) : ∃ g, Section U (F ∘ Punctured.square u) g := by
  have l := disk_sq a
  have y : AnalyticOnNhd ℂ (mobius (u^2) ∘ G) U :=
    fun z e ↦ (mob_ana l _ (h.into e)).comp (h.ana _ e)
  have j (z) (e : z ∈ U) : (mobius (u^2) ∘ G) z ≠ 0 := by
    intro s
    have d := (mobius_eq_zero_iff l (mem_ball_zero_iff.mp (h.into e))).mp s
    apply k
    rw [d,h.back z e]
    exact e
  obtain ⟨g,p,q,o⟩ := b.choose y j m (show _ = u^2 by rw [comp_apply,h.zero,mobius_zero])
  have t (z) (s : z ∈ U) : ‖g z‖ < 1 := by
    have e := norm_mobius_lt_one l (mem_ball_zero_iff.mp (h.into s))
    rw [show mobius (u^2) (G z) = (g z)^2 from o _ s,norm_pow] at e
    nlinarith
  refine ⟨mobius u ∘ g,fun z s ↦ (mob_ana a _ (mem_ball_zero_iff.mpr
    (t z s))).comp (p z s),fun z s ↦ mapsTo_mobius a (mem_ball_zero_iff.mpr (t z s)),
    by simp [q],?_⟩
  intro z s
  have v : mobius (u^2) (G z) = (g z)^2 := o _ s
  rw [comp_apply,Punctured.square,comp_apply,mobius_mobius a (t _ s),← v,
    mobius_mobius l (mem_ball_zero_iff.mp (h.into s)),h.back z s]

end Shape

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

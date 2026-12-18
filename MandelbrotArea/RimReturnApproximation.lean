module

public import MandelbrotArea.RimReturnSection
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
# Finite square-root constructions of univalent maps into patches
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

/-- A section of the projection on a patch forces injectivity on
every centered subdisk whose image stays within that patch. -/
public theorem Section.inj (h : Section U F G) (p : Projection 0 U F)
    (b : 0 < r) (l : r < 1) (s : MapsTo F (ball 0 r) U)
    (q : 0 < ‖deriv F 0‖) : InjOn F (ball 0 r) := by
  have m := ball_subset_ball (x:=(0:ℂ)) l.le
  have a : AnalyticOnNhd ℂ (G ∘ F) (ball 0 r) :=
    fun _ e ↦ (h.ana _ (s e)).comp (p.ana _ (m e))
  have e : (0:ℂ) ∈ ball 0 r := mem_ball_self b
  have d : G ∘ F =ᶠ[𝓝 0] id := by
    have D := (p.ana _ origin).hasStrictDerivAt.eventually_left_inverse (norm_pos_iff.mp q)
    have v : ContinuousAt (G ∘ F) 0 := (a _ e).continuousAt
    rw [ContinuousAt,comp_apply,p.at_zero,h.zero] at v
    filter_upwards [D,v.eventually D,isOpen_ball.mem_nhds e] with x x₀ y j
    rw [comp_apply,h.back _ (s j),x₀] at y
    exact y.symm
  have u := a.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
    (convex_ball _ _).isPreconnected e d
  exact fun x j y k f ↦ (u j).symm.trans ((congrArg G f).trans (u k))

public theorem approximation (h : Patch U) (p : 0 < r) (l : r < 1)
    (m : (0:ℂ) ∈ U) (o : 0 < R) (v : U ⊆ ball 0 R) :
    ∃ F G, AnalyticOnNhd ℂ F disk ∧ F 0 = 0 ∧ Section U F G ∧
      MapsTo F (ball 0 r) U ∧ InjOn F (ball 0 r) := by
  obtain ⟨ρ,w,k⟩ := Metric.isOpen_iff.mp h.isOpen _ m
  let t := 1-(1-r)^2/8
  have a : 0 ≤ t := by unfold t;nlinarith
  have b : t < 1 := by unfold t;linarith only [sq_pos_of_pos (sub_pos.mpr l)]
  by_contra! z
  have T (n : ℕ) : ∃ F G, Projection 0 U F ∧ Section U F G ∧ ‖deriv F 0‖ ≤ R*t^n := by
    induction n with
    | zero =>
      rw [pow_zero,mul_one]
      exact section_start o v
    | succ i ih =>
      obtain ⟨F,G,d,e,y⟩ := ih
      obtain ⟨x,s,j⟩ : ∃ x ∈ ball (0:ℂ) r, F x ∉ U := by
        by_contra! k₀
        have M : MapsTo F (ball 0 r) U := fun _ u ↦ k₀ _ u
        exact z F G d.ana d.at_zero e M (e.inj d p l M (w.trans_le (d.lower w k)))
      obtain ⟨u,J⟩ := Ramified.root 0 x
      rw [quad,add_zero] at J
      subst x
      obtain ⟨j₀,b₀⟩ := Punctured.progress p l (mem_ball_zero_iff.mp s)
      obtain ⟨q,g⟩ := d.descend j₀ j
      obtain ⟨g₀,a₀⟩ := e.step h m j₀ j
      exact ⟨_,_,q,a₀,by rw [g,pow_succ t,← mul_assoc R];exact mul_le_mul y b₀ (by positivity) (by positivity)⟩
  obtain ⟨n,g⟩ := exists_pow_lt_of_lt_one (div_pos w o) b
  obtain ⟨F,G,d,_,e⟩ := T n
  exact ((lt_div_iff₀' o).mp g).not_ge ((d.lower w k).trans e)

end Shape

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

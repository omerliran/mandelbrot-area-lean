module

public import MandelbrotArea.UniformizeLift
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Schwarz.Mobius

/-!
# An omitted value improves the separation of two markings
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Extremal
open Renorm Renorm.Recurrence
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {ι : Type} {L : Filter ι} [NeBot L] {F G : ι → ℂ → ℂ}

/-- Bounded univalent maps normalized by the first marking. -/
public structure Fixed (f : ℂ → ℂ) (U : Set ℂ) (a : ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f U
  into : MapsTo f U Renorm.disk
  inj : InjOn f U
  center : f a = 0

public lemma turn (u : w ∈ Renorm.disk) (m : MapsTo f U Renorm.disk)
    (d : AnalyticOnNhd ℂ f U) (i : InjOn f U) :
    AnalyticOnNhd ℂ (mobius w ∘ f) U ∧ MapsTo (mobius w ∘ f) U Renorm.disk ∧
      InjOn (mobius w ∘ f) U := by
  have b := mem_ball_zero_iff.mp u
  exact ⟨fun z l ↦ (contDiffAt_mobius (n:=⊤) b
    (mem_ball_zero_iff.mp (m l))).analyticAt.comp (d _ l),
    (mapsTo_mobius b).comp m,(injOn_mobius b).comp i m⟩

/-- If an image omits a disk point, one square root strictly increases
the separation of any two prescribed markings. -/
public lemma Fixed.improve (j : Fixed f U a) (o : IsOpen U)
    (s : IsSimplyConnected U) (i : a ∈ U) (l : b ∈ U) (ne : a ≠ b)
    (p : w ∈ Renorm.disk) (v : w ∉ f '' U) :
    ∃ g : ℂ → ℂ, Fixed g U a ∧ ‖f b‖ < ‖g b‖ := by
  obtain ⟨d,m,q⟩ := turn p j.into j.analytic j.inj
  have u : 0 ∉ (mobius w ∘ f) '' U := by
    rintro ⟨z,k,e⟩
    exact v ⟨z,k,((mobius_eq_zero_iff (mem_ball_zero_iff.mp p)
      (mem_ball_zero_iff.mp (j.into k))).mp e).symm⟩
  obtain ⟨r,h,t⟩ := root o s d u
  have k : MapsTo r U Renorm.disk := fun z j ↦ disk_unsquare (by rw [t];exact m j)
  have r₀ : InjOn r U := fun x e y c a ↦ q e c (by rw [← t,← t,a])
  obtain ⟨d₁,m₁,q₁⟩ := turn (k i) k h r₀
  refine ⟨_,⟨d₁,m₁,q₁,mobius_self⟩,?_⟩
  have x : 0 < ‖mobius (r a) (r b)‖ := by
    rw [norm_pos_iff]
    exact fun e ↦ ne (q₁ i l (by simp only [comp_apply,mobius_self,e]))
  have y := norm_mobius_lt_one
    (show ‖-r a‖ < 1 by rw [norm_neg];exact mem_ball_zero_iff.mp (k i))
    (mem_ball_zero_iff.mp (k l))
  have z := mobius_pair (r a) (r b)
  rw [t,t,comp_apply,comp_apply,j.center,mobius_zero,mobius_mobius
    (mem_ball_zero_iff.mp p) (mem_ball_zero_iff.mp (j.into l))] at z
  rw [z,comp_apply]
  exact mul_lt_of_lt_one_right x y

end Extremal
end
end MandelbrotArea.Periods.Parapuzzle

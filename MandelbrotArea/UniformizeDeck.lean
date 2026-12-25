module

public import MandelbrotArea.UniformizeFlip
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
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz

/-!
# Holomorphy of a continuous deck transformation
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

/-- A continuous deck involution. Holomorphy of the involution follows
from that of the map, with no differentiability of the moving chart. -/
public structure Pairing (f g : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f Renorm.disk
  cont : ContinuousOn g Renorm.disk
  into : MapsTo g Renorm.disk Renorm.disk
  twice : ∀ x ∈ Renorm.disk, g (g x) = x
  center : g 0 = 0
  fixed : ∀ x ∈ Renorm.disk, g x = x → x = 0
  fiber : ∀ x ∈ Renorm.disk, ∀ y ∈ Renorm.disk, f x = f y ↔ y = x ∨ y = g x

public lemma Pairing.local_inj (p : Pairing f g)
    (i : x ∈ Renorm.disk) (k : x ≠ 0) : ∃ A, IsOpen A ∧ x ∈ A ∧ InjOn f A := by
  obtain ⟨A,B,o,v,j,l,d⟩ := t2_separation (show x ≠ g x from fun e ↦ k (p.fixed x i e.symm))
  let W := Renorm.disk ∩ g ⁻¹' B
  refine ⟨A ∩ W,o.inter (p.cont.isOpen_inter_preimage isOpen_ball v),⟨j,i,l⟩,?_⟩
  intro a ha b hb e
  rcases (p.fiber a ha.2.1 b hb.2.1).mp e with m|m
  · exact m.symm
  exact (Set.disjoint_left.mp d hb.1 (m.symm ▸ (show g a ∈ B from ha.2.2))).elim

public lemma Pairing.sign (p : Pairing f g) :
    ∀ x ∈ Renorm.disk, g x = -x := by
  have v (x) (i : x ∈ Renorm.disk) (h : x ≠ 0) : AnalyticAt ℂ g x := by
    have k : g x ≠ 0 := fun b ↦ h (by rw [← p.twice _ i,b,p.center])
    obtain ⟨A,o,j,l⟩ := p.local_inj (p.into i) k
    apply through o j l (p.analytic _ (p.into i)) (p.cont.continuousAt (isOpen_ball.mem_nhds i))
    apply (p.analytic x i).congr
    filter_upwards [isOpen_ball.eventually_mem i] with z m
    exact (p.fiber z m _ (p.into m)).mpr (Or.inr rfl)
  apply involution _ p.into p.center p.twice p.fixed
  intro x i
  by_cases e : x = 0
  · subst x
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
      (p.cont.continuousAt (isOpen_ball.mem_nhds i))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds i)] with z n m
    exact (v z m n).differentiableAt
  exact v _ i e

end Extremal
end
end MandelbrotArea.Periods.Parapuzzle

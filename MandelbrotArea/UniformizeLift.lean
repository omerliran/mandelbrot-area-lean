module

public import MandelbrotArea.DiskPairs
public import MandelbrotArea.SpacingMotion
public import MandelbrotArea.FatouLimit
public import MandelbrotArea.TargetChart
public import MandelbrotArea.SquaringChart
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
# Analytic lifts on a moving topological disk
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

/-- An analytic equation in a continuous moving point, solved on a
locally injective branch. -/
public lemma through (o : IsOpen U) (d : g x ∈ U) (l : InjOn f U)
    (u : AnalyticAt ℂ f (g x)) (c : ContinuousAt g x)
    (v : AnalyticAt ℂ (f ∘ g) x) : AnalyticAt ℂ g x := by
  have e := (inverse_analytic o l d u).comp (f:=f ∘ g) v
  apply e.congr
  filter_upwards [c.eventually (o.eventually_mem d)] with z i
  exact l.leftInvOn_invFunOn i

public lemma unsquare (c : ContinuousAt f x) (v : AnalyticAt ℂ (fun z ↦ f z ^ 2) x)
    (i : f x ≠ 0) : AnalyticAt ℂ f x := by
  obtain ⟨A,D,o,d,j,k,w⟩ := t2_separation (show f x ≠ -f x from
    fun h ↦ i (neg_eq_self.mp h.symm))
  let W := A ∩ (fun z : ℂ ↦ -z) ⁻¹' D
  refine through (f:=fun z : ℂ ↦ z^2) (U:=W) (o.inter (d.preimage continuous_neg))
    ⟨j,k⟩ ?_ (analyticAt_id.fun_pow 2) c v
  intro z b y h e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with a|a
  · exact a
  exact (Set.disjoint_left.mp w b.1 (show z ∈ D from a.symm ▸
    (show -y ∈ D from h.2))).elim

public lemma root (o : IsOpen U) (s : IsSimplyConnected U)
    (a : AnalyticOnNhd ℂ f U) (i : 0 ∉ f '' U) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ ∀ z, g z ^ 2 = f z := by
  obtain ⟨g,c,d⟩ := Complex.exists_continuousOn_pow_eq s o a.continuousOn i
    (by decide : 2 ≠ 0)
  refine ⟨g,?_,d⟩
  intro x h
  apply unsquare (c.continuousAt (o.mem_nhds h))
  · rw [show (fun z ↦ g z ^ 2) = f from funext d]
    exact a x h
  intro k
  exact i ⟨x,h,by rw [← d,k];simp⟩

end Extremal
end
end MandelbrotArea.Periods.Parapuzzle

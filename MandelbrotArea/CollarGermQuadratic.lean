module

public import MandelbrotArea.CollarGermMark
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The endpoint at the ordinary quadratic family uses only a germ
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Collar
open Motion Outside Renorm Renorm.Julia Renorm.Access Gluing Rim
open Renorm.Envelope

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {J L : ι → Set ℂ}

public lemma ordinary_buffer (h : w ∈ M) :
    Buffer (fun t ↦ quad (w+t)) 0 (ball 0 3) := by
  refine ⟨(isCompact_closedBall (0:ℂ) 3).of_isClosed_subset isClosed_closure
    closure_ball_subset_closedBall,fun x _ ↦ ?_,?_⟩
  · change ContinuousAt (fun p : ℂ × ℂ ↦ p.2^2+(w+p.1)) (0,x)
    fun_prop
  intro z _ b
  rw [mem_ball,dist_zero_right]
  by_contra! l
  have r := closure_ball_subset_closedBall b
  rw [mem_closedBall,dist_zero_right,add_zero,quad] at r
  have p := norm_sub_norm_le (z^2) (-w)
  rw [norm_pow,norm_neg,sub_neg_eq_add] at p
  nlinarith [show ‖w‖ ≤ 2 from critical_bound h 0]

public lemma small (l : x ∈ filled (quad w) (ball 0 3)) : x ∈ boundedSet w :=
  ⟨3,fun n ↦ (show ‖(quad w)^[n] x‖ < 3 by
    simpa only [mem_ball,dist_zero_right] using l n).le⟩

public lemma ordinary_filled (h : w ∈ M) : filled (quad w) (ball 0 3) = body w := by
  refine Subset.antisymm (fun _ l ↦ ?_) ?_
  · rw [← boundedSet_eq h]
    exact small l
  intro z l n
  rw [mem_ball,dist_zero_right]
  exact lt_of_le_of_lt (l n) (by norm_num)

/-- The quadratic endpoint of a patch. Only a germ of the family near
the central filled set is required. -/
public theorem last {F : ℂ → ℂ → ℂ}
    (h : w ∈ M) (d : Buffer F 0 U) (o : IsOpen U)
    (y : filled (F 0) U = body w)
    (e : ∀ x ∈ body w, ∀ᶠ p : ℂ × ℂ in 𝓝 (0,x),
      F p.1 p.2 = quad (w+p.1) p.2)
    (i : Marks F 0 U f) : ∀ᶠ t in 𝓝 (0:ℂ), f t ∈ M → f t = w+t := by
  have j := d.agree (ordinary_buffer h) o isOpen_ball (by rw [y,add_zero,ordinary_filled h])
    (by rw [y];exact e)
  filter_upwards [j,i] with t b c m
  obtain ⟨D,H,p,r⟩ := c
  have k := p.critical.mp m
  rw [r,b.1] at k
  have l : w+t ∈ M := small k
  have a := p.chart m
  rw [r,b.1,ordinary_filled l] at a
  apply Eq.symm
  apply Bridge.ordinary (H:=H) l m
  obtain ⟨W,g,u,z⟩ := b.2
  rw [b.1,ordinary_filled l] at u
  obtain ⟨T,j',v,q⟩ := a.near
  refine ⟨a.principal,a.image,a.conformal,W ∩ T,g.inter j',subset_inter u v,?_⟩
  intro x hx
  rw [← show F t x = quad (w+t) x from z hx.1,q x hx.2]

end Collar
end
end MandelbrotArea.Periods.Parapuzzle

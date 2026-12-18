module

public import MandelbrotArea.PerturbCover
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Analytic continuation through every solution in the bidisk
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

variable {u₀ : ℂ × ℂ}

@[expose] public def bidisk := ball (0:ℂ × ℂ) 1

@[expose] public def line (z : ℂ × ℂ) := (z.1,(0:ℂ),z.2)

public lemma line_analytic (z : ℂ × ℂ) : AnalyticAt ℂ line z :=
  analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)

public lemma in_bidisk : u₀ ∈ bidisk ↔ ‖u₀.1‖ < 1 ∧ ‖u₀.2‖ < 1 := by
  rw [bidisk,mem_ball_zero_iff,Prod.norm_def,max_lt_iff]

public lemma line_target (h : u₀ ∈ bidisk) : line u₀ ∈ target :=
  ⟨(in_bidisk.mp h).1,rfl,(in_bidisk.mp h).2⟩

namespace Deformation
variable (d : Deformation T)
include d

public lemma continuous_lift (h : p ∈ exactSet T k) (t : u₀ ∈ bidisk)
    (s : system T k p = line u₀) :
    ∃ v : ℂ × ℂ → ℂ × ℂ × ℂ, ContinuousOn v bidisk ∧ v u₀ = p ∧
      ∀ z ∈ bidisk, v z ∈ exactSet T k ∧ system T k (v z) = line z := by
  classical
  obtain ⟨K,q⟩ := d.domain h.2.pos
  let o : bidisk := ⟨u₀,t⟩
  let _ : ContractibleSpace bidisk :=
    (convex_ball (0:ℂ × ℂ) 1).contractibleSpace ⟨u₀,t⟩
  let _ : LocallyPathConnectedSpace bidisk := isOpen_ball.locallyPathConnectedSpace
  let f : C(bidisk,ℂ × ℂ × ℂ) :=
    ⟨line ∘ Subtype.val,(continuous_iff_continuousAt.mpr
      (fun z ↦ (line_analytic z).continuousAt)).comp continuous_subtype_val⟩
  let x : K := ⟨p,interior_subset (q.contains h)⟩
  obtain ⟨v,⟨hv,lift⟩,_⟩ := (d.cover q).existsUnique_continuousMap_lifts f
    (a₀:=o) (e₀:=x) s (fun z ↦ line_target z.property)
  let V := fun z ↦ if a : z ∈ bidisk then (v ⟨z,a⟩).val else p
  have val (z) (hz : z ∈ bidisk) : V z = (v ⟨z,hz⟩).val := by simp [V,hz]
  refine ⟨V,?_,(val u₀ t).trans (congrArg Subtype.val hv),?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp v.continuous).congr (fun z ↦ (val z z.property).symm)
  · intro z hz
    rw [val z hz]
    have r : system T k (v ⟨z,hz⟩) = line z := congrFun lift ⟨z,hz⟩
    exact ⟨q.exact _ (v ⟨z,hz⟩).property (by rw [r];exact line_target hz),r⟩

public theorem analytic_lift (h : p ∈ exactSet T k) (t : u₀ ∈ bidisk)
    (s : system T k p = line u₀) :
    ∃ v : ℂ × ℂ → ℂ × ℂ × ℂ, AnalyticOnNhd ℂ v bidisk ∧ v u₀ = p ∧
      ∀ z ∈ bidisk, v z ∈ exactSet T k ∧ system T k (v z) = line z := by
  obtain ⟨v,c,b,q⟩ := d.continuous_lift h t s
  refine ⟨v,?_,b,q⟩
  intro z hz
  have k' := (q z hz).1
  let L := fderiv ℂ (system T k) (v z)
  let i := (LinearEquiv.ofBijective L.toLinearMap (d.regular k')).toContinuousLinearEquiv
  have a := d.analytic_system (solves k').1
  have u : HasStrictFDerivAt (system T k) i.toContinuousLinearMap (v z) := a.hasStrictFDerivAt
  let P := u.toOpenPartialHomeomorph (system T k)
  have src : v z ∈ P.source := u.mem_toOpenPartialHomeomorph_source
  have j := P.analyticAt_symm' (i:=i) src a rfl
  apply (j.comp_of_eq (line_analytic z) (q z hz).2.symm).congr
  have r := c.continuousAt (isOpen_ball.mem_nhds hz)
  filter_upwards [isOpen_ball.eventually_mem hz,r.eventually (P.open_source.eventually_mem src)]
    with y hy sy
  have en : line y = P (v y) := (q y hy).2.symm
  simp only [comp_apply,en,P.left_inv sy]

end Deformation

end
end MandelbrotArea.Periods.Perturbation

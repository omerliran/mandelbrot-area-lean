module

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.CauchyIntegral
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
# Holomorphic implicit solutions of one equation
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g h : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

public lemma along (q : AnalyticAt ℂ F (a,b)) (l : HasDerivAt f u z)
    (p : HasDerivAt g v z) (e : f z = a) (d : g z = b) :
    HasDerivAt (fun t ↦ F (f t,g t)) (fderiv ℂ F (a,b) (u,v)) z :=
  q.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ (l.prodMk p) (Prod.ext e.symm d.symm)

public lemma vertical (q : AnalyticAt ℂ F (a,b)) (v : ℂ) :
    fderiv ℂ F (a,b) (0,v) = deriv (fun t ↦ F (a,t)) b * v := by
  have d := (along q (hasDerivAt_const b a) (hasDerivAt_id' b) rfl rfl).deriv
  rw [d,show ((0:ℂ),v) = v • ((0:ℂ),(1:ℂ)) by simp,map_smul,smul_eq_mul,mul_comm]

public lemma horizontal (q : AnalyticAt ℂ F (a,b)) (v : ℂ) :
    fderiv ℂ F (a,b) (v,0) = deriv (fun t ↦ F (t,b)) a * v := by
  have d := (along q (hasDerivAt_id' a) (hasDerivAt_const a b) rfl rfl).deriv
  rw [d,show (v,(0:ℂ)) = v • ((1:ℂ),(0:ℂ)) by simp,map_smul,smul_eq_mul,mul_comm]

public lemma along_pair (q : AnalyticAt ℂ F (a,b)) (l : HasDerivAt f u z)
    (p : HasDerivAt g v z) (e : f z = a) (d : g z = b) :
    HasDerivAt (fun t ↦ F (f t,g t))
      (deriv (fun t ↦ F (t,b)) a * u + deriv (fun t ↦ F (a,t)) b * v) z := by
  apply (along q l p e d).congr_deriv
  rw [← horizontal q,← vertical q,← map_add]
  simp

public lemma implicit_zero (q : AnalyticAt ℂ F (a,b)) (e : F (a,b) = 0)
    (d : deriv (fun t ↦ F (a,t)) b ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a = b ∧ ∀ᶠ t in 𝓝 a, F (t,g t) = 0 := by
  let V := fun x : ℂ × ℂ ↦ (x.1,F x)
  have h : AnalyticAt ℂ V (a,b) := analyticAt_fst.prod q
  let L := fderiv ℂ V (a,b)
  have ker (x : ℂ × ℂ) (hx : L x = 0) : x = 0 := by
    obtain ⟨u,v⟩ := x
    have eq : L (u,v) = (u,fderiv ℂ F (a,b) (u,v)) := by
      rw [show L = _ from ((hasFDerivAt_fst (𝕜:=ℂ)).prodMk
        q.differentiableAt.hasFDerivAt).fderiv]
      rfl
    rw [eq,Prod.ext_iff] at hx
    obtain ⟨rfl : u = 0,hy⟩ := hx
    rw [vertical q] at hy
    exact Prod.ext rfl ((mul_eq_zero.mp hy).resolve_left d)
  have inj : Injective L := fun x y k ↦
    sub_eq_zero.mp (ker (x-y) (by rw [map_sub,k,sub_self]))
  have bij : Bijective L := ⟨inj,(LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp inj⟩
  let i := (LinearEquiv.ofBijective L.toLinearMap bij).toContinuousLinearEquiv
  have dr : HasStrictFDerivAt V i.toContinuousLinearMap (a,b) := h.hasStrictFDerivAt
  let U : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) := dr.toOpenPartialHomeomorph _
  have mem : (a,b) ∈ U.source := dr.mem_toOpenPartialHomeomorph_source
  let p := fun t : ℂ ↦ (t,(0:ℂ))
  have atp : U (a,b) = p a := Prod.ext rfl e
  have l : AnalyticAt ℂ p a := analyticAt_id.prod analyticAt_const
  have inv := (U.analyticAt_symm' (i:=i) mem h rfl).comp_of_eq l atp.symm
  refine ⟨fun t ↦ (U.symm (p t)).2,analyticAt_snd.comp inv,?_,?_⟩
  · change (U.symm (p a)).2 = b
    rw [← atp,U.left_inv mem]
  have m : U.target ∈ 𝓝 (p a) := atp ▸ U.open_target.mem_nhds (U.map_source mem)
  filter_upwards [l.continuousAt.preimage_mem_nhds m] with t ht
  have f : (U.symm (p t)).1 = t := congrArg Prod.fst (U.right_inv ht)
  have g : F (U.symm (p t)) = 0 := congrArg Prod.snd (U.right_inv ht)
  exact (congrArg F (Prod.ext f.symm rfl : (t,(U.symm (p t)).2) = _)).trans g

end
end MandelbrotArea.Periods.Perturbation

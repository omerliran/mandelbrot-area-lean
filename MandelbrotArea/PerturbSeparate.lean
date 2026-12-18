module

public import MandelbrotArea.PerturbCompact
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
# Separating exact periods from shorter attracting returns
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

namespace Deformation
variable (d : Deformation T)
include d

public lemma regular (h : p ∈ exactSet T k) :
    Bijective (fderiv ℂ (system T k) p) :=
  block (H:=fun z : ℂ × ℂ × ℂ ↦ equations (T z.1) k z.2)
    ((d.diff (solves h).1).prod (d.weight (solves h).1)) h.2.bijective

public lemma confined (o : 0 < k) (h : p ∈ solutions T k) :
    Confined (T p.1) p.2.1 p.2.2 :=
  within (d.small _ h.1.disk) h.1.param o (fun i hi ↦ h.1.iter i hi.le)
    (in_target.mp h.2).2.1

public lemma cycle_injective (o : 0 < k) (h : p ∈ solutions T k) :
    ∃ V ∈ 𝓝 p, InjOn (cycle T k) V := by
  have j := d.confined o h
  have y := j.residual k
  have b := scalar (j.regular (k:=k) (in_target.mp h.2).2.2)
  have g := block (H:=residual (T p.1) k) y b
  have l : AnalyticAt ℂ (fun z : ℂ × ℂ × ℂ ↦ (z.2.1,residual (T z.1) k z.2)) p :=
    (analyticAt_fst.comp analyticAt_snd).prod (d.diff h.1)
  exact local_injective (analyticAt_fst.prod l) (block l g)

public lemma avoid_exact (o : 0 < k) (h : p ∈ solutions T k)
    (s : p ∉ exactSet T k) : p ∉ closure (exactSet T k) := by
  have b := in_target.mp h.2
  obtain ⟨i,l,e⟩ : ∃ i ∈ Ioo 0 k, orbitAt T i p = p.2.2 := by
    by_contra! v
    exact s ⟨b.1,d.confined o h,o,least o b.2.1 v,b.2.2⟩
  obtain ⟨V,m,j⟩ := d.cycle_injective o h
  let f := fun z : ℂ × ℂ × ℂ ↦ (z.1,z.2.1,orbitAt T i z)
  have c : ContinuousAt f p := continuous_fst.continuousAt.prodMk_nhds
    ((continuous_fst.comp continuous_snd).continuousAt.prodMk_nhds
    (d.iterate h.1 (by have := l.2;omega)).continuousAt)
  have r : V ∈ 𝓝 (f p) := by unfold f;rw [e];exact m
  intro y
  obtain ⟨z,hz,hv,hw⟩ := ((mem_closure_iff_frequently.mp y).and_eventually
    ((eventually_mem_set.mpr m).and (c.eventually (eventually_mem_set.mpr r)))).exists
  have w : (act (T z.1) z.2.1)^[k] (orbitAt T i z) = orbitAt T i z :=
    hz.2.periodic.apply_iterate i
  have t : cycle T k z = cycle T k (f z) := by
    simp only [cycle,f,residual,turn,hz.2.fixed,w,sub_self]
  exact hz.2.early i l (congrArg (fun z ↦ z.2.2) (j hw hv t.symm))

public lemma avoid_short (h : p ∈ exactSet T k) :
    p ∉ closure (solutions T k \ exactSet T k) := by
  have t : ∀ᶠ z in 𝓝 p, ∀ i ∈ Ioo 0 k, orbitAt T i z ≠ z.2.2 := by
    apply (eventually_all_finite (finite_Ioo _ _)).mpr
    intro i l
    have u := (d.iterate (solves h).1 (i:=i) (by have := l.2;omega)).continuousAt
    have v := (u.sub (continuous_snd.comp continuous_snd).continuousAt).eventually_ne
      (sub_ne_zero.mpr (h.2.early i l))
    exact v.mono fun _ w ↦ sub_ne_zero.mp w
  intro e
  obtain ⟨z,⟨m,n⟩,l⟩ := ((mem_closure_iff_frequently.mp e).and_eventually t).exists
  have b := in_target.mp m.2
  exact n ⟨b.1,d.confined h.2.pos m,h.2.pos,least h.2.pos b.2.1 l,b.2.2⟩

public theorem separate (o : 0 < k) :
    SeparatedNhds (exactSet T k) (solutions T k \ exactSet T k) :=
  separatedNhds_iff_disjoint.mpr (completely_normal
    (disjoint_left.mpr fun _ y h ↦ d.avoid_exact o h.1 h.2 y)
    (disjoint_left.mpr fun _ h y ↦ d.avoid_short h y))

end Deformation

end
end MandelbrotArea.Periods.Perturbation

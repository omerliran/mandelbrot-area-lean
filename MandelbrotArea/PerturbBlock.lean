module

public import MandelbrotArea.PerturbJacobian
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
# Block triangular inversion and local uniqueness
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

section
variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]

public lemma block {H : E × D → D} {b : E} {x : D}
    (h : AnalyticAt ℂ H (b,x)) (p : Bijective (fderiv ℂ (fun y ↦ H (b,y)) x)) :
    Bijective (fderiv ℂ (fun z ↦ (z.1,H z)) (b,x)) := by
  let L := fderiv ℂ (fun z ↦ (z.1,H z)) (b,x)
  have d := h.differentiableAt.hasFDerivAt
  have m : HasFDerivAt (fun y ↦ H (b,y))
      ((fderiv ℂ H (b,x)).comp (ContinuousLinearMap.inr ℂ E D)) x :=
    d.comp x (hasFDerivAt_prodMk_right b x)
  have t (u : E × D) : L u = (u.1,fderiv ℂ H (b,x) u) := by
    rw [show L = _ from ((hasFDerivAt_fst (𝕜:=ℂ)).prodMk d).fderiv]
    rfl
  have ker (y : E × D) (e : L y = 0) : y = 0 := by
    obtain ⟨u,v⟩ := y
    rw [t,Prod.ext_iff] at e
    obtain ⟨rfl : u = 0,k⟩ := e
    refine Prod.ext rfl (p.1 ?_)
    change fderiv ℂ (fun y ↦ H (b,y)) x v = fderiv ℂ (fun y ↦ H (b,y)) x 0
    rw [map_zero,m.fderiv]
    exact k
  have inj : Injective L := fun z w e ↦
    sub_eq_zero.mp (ker (z-w) (by rw [map_sub,e,sub_self]))
  exact ⟨inj,(LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mp inj⟩

omit [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D] in
public lemma local_injective {H : E → E} {x : E}
    (h : AnalyticAt ℂ H x) (p : Bijective (fderiv ℂ H x)) :
    ∃ V ∈ 𝓝 x, InjOn H V := by
  let L := fderiv ℂ H x
  let i := (LinearEquiv.ofBijective L.toLinearMap p).toContinuousLinearEquiv
  have d : HasStrictFDerivAt H i.toContinuousLinearMap x := h.hasStrictFDerivAt
  let _ := FiniteDimensional.complete ℂ E
  let U := d.toOpenPartialHomeomorph H
  have v : x ∈ U.source := d.mem_toOpenPartialHomeomorph_source
  exact ⟨U.source,U.open_source.mem_nhds v,U.injOn⟩

end

public lemma scalar {q : ℂ → ℂ} (d : deriv q x ≠ 0) :
    Bijective (fderiv ℂ q x) := by
  have k (z : ℂ) : fderiv ℂ q x z = z * deriv q x := by
    rw [← fderiv_apply_one_eq_deriv,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
  exact ⟨fun y z e ↦ mul_right_cancel₀ d (by rw [← k,← k,e]),
    fun y ↦ ⟨y / deriv q x,by rw [k,div_mul_cancel₀ _ d]⟩⟩

end
end MandelbrotArea.Periods.Perturbation

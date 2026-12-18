module

public import MandelbrotArea.AnalyticCoefficients
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
Separating the implicit factor in a rational diagonal

For τ = x C(x,τ) the polynomial z - x C(x,z) has a factor
z - τ. The other factor is a unit whose restriction to the
branch is the ordinary partial derivative in z.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Diagonal
noncomputable section

@[expose] public def normal (C : Plane) (z s : ℂ) := 1-s*C (z*s) z
@[expose] public def pivot (C : Plane) (x z : ℂ) := 1-x*dy C x z

public structure Implicit (C : Plane) (τ : ℂ → ℂ) : Prop where
  polynomial : Poly C
  regular : AnalyticAt ℂ τ 0
  fixed : ∀ᶠ x in 𝓝 0, τ x = x*C x (τ x)

variable {C U A D : Plane} {τ : ℂ → ℂ}

public lemma Implicit.zero (h : Implicit C τ) : τ 0 = 0 := by
  simpa using h.fixed.self_of_nhds

public theorem Implicit.factor (h : Implicit C τ) :
    ∃ U, PolyY U ∧ U 0 0 = 1 ∧ (∀ x, U x (τ x) = pivot C x (τ x)) ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 (0,0),
        normal C p.1 p.2 = (1-p.2*C (p.1*p.2) (τ (p.1*p.2)))*U (p.1*p.2) p.1 := by
  obtain ⟨L,l,e⟩ := h.polynomial.in_y.split h.regular
  refine ⟨fun x z ↦ 1-x*L x z,Poly.one.in_y.sub (Poly.X.in_y.mul l),by simp,
    fun x ↦ by dsimp; rw [h.polynomial.in_y.at_branch l e,pivot],?_⟩
  have m : Tendsto (fun p : ℂ × ℂ ↦ p.1*p.2) (𝓝 (0,0)) (𝓝 0) := by
    simpa [Pi.mul_def] using ((continuous_fst.mul continuous_snd : Continuous
      (fun p : ℂ × ℂ ↦ p.1*p.2)).tendsto (0,0))
  filter_upwards [m.eventually h.fixed] with p t
  have b := e (p.1*p.2) p.1
  conv_rhs at b => rw [t]
  rw [normal,show C (p.1*p.2) p.1 = _ from sub_eq_iff_eq_add.mp b]
  ring

@[expose] public def sectionValue (A D : Plane) (τ : ℂ → ℂ) (x : ℂ) :=
  A x (τ x) / D x (τ x)

public theorem division (a : PolyY A) (d : PolyY D) (u : D 0 0 ≠ 0)
    (t : AnalyticAt ℂ τ 0) (v : τ 0 = 0) :
    ∃ W : Plane, AnalyticAt ℂ (uncurry W) (0,0) ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 (0,0),
        A p.1 p.2 / D p.1 p.2 =
          sectionValue A D τ p.1 + (p.2-τ p.1)*W p.1 p.2 := by
  have ne : D 0 (τ 0) ≠ 0 := by rwa [v]
  have r : AnalyticAt ℂ (sectionValue A D τ) 0 :=
    (a.along t).fun_div (d.along t) ne
  obtain ⟨L,l,e⟩ := (a.sub ((PolyY.base r).mul d)).split t
  refine ⟨fun x z ↦ L x z / D x z,(l.analytic 0).fun_div (d.analytic 0) u,?_⟩
  filter_upwards [(d.analytic 0).continuousAt.eventually_ne u,
    (continuous_fst.tendsto (0,0)).eventually ((d.along t).continuousAt.eventually_ne ne)]
    with p dp dt
  have j := e p.1 p.2
  have z : sectionValue A D τ p.1 * D p.1 (τ p.1) = A p.1 (τ p.1) := div_mul_cancel₀ _ dt
  rw [z,sub_self,sub_zero] at j
  rw [← mul_div_assoc,← j]
  change D p.1 p.2 ≠ 0 at dp
  field_simp
  ring

public lemma Implicit.regular_part (h : Implicit C τ)
    (a : PolyY A) (d : PolyY D) (u : D 0 0 ≠ 0) :
    ∃ W : Plane, AnalyticAt ℂ (uncurry W) (0,0) ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 (0,0),
        A (p.1*p.2) p.1 / (normal C p.1 p.2 * D (p.1*p.2) p.1) =
          kernel (sectionValue A (fun x z ↦ pivot C x z * D x z) τ)
            (fun x ↦ C x (τ x)) p.1 p.2 + p.1 * W (p.1*p.2) p.1 := by
  obtain ⟨U,t,y,v,e⟩ := h.factor
  obtain ⟨W,w,l⟩ := division a (t.mul d) (by rw [y,one_mul]; exact u) h.regular h.zero
  refine ⟨W,w,?_⟩
  have m : Tendsto (fun p : ℂ × ℂ ↦ (p.1*p.2,p.1)) (𝓝 (0,0)) (𝓝 (0,0)) := by
    simpa using ((continuous_fst.mul continuous_snd).prodMk continuous_fst).tendsto
      ((0:ℂ),(0:ℂ))
  have an := h.polynomial.along h.regular
  have b : ContinuousAt (fun p : ℂ × ℂ ↦ 1-p.2*C (p.1*p.2) (τ (p.1*p.2))) (0,0) :=
    continuousAt_const.sub (continuousAt_snd.mul
      (an.continuousAt.comp_of_eq (continuousAt_fst.mul continuousAt_snd) (zero_mul _)))
  filter_upwards [m.eventually l,e,((continuous_fst.tendsto _).comp m).eventually h.fixed,
    b.eventually_ne (y:=0) (by simp)] with p q dp fp np
  change τ (p.1*p.2) = (p.1*p.2)*C (p.1*p.2) (τ (p.1*p.2)) at fp
  change A (p.1*p.2) p.1 / (U (p.1*p.2) p.1 * D (p.1*p.2) p.1) =
    sectionValue A (fun x z ↦ U x z * D x z) τ (p.1*p.2) +
    (p.1-τ (p.1*p.2))*W (p.1*p.2) p.1 at q
  simp only [sectionValue] at q
  rw [v,show p.1-τ (p.1*p.2) = p.1*(1-p.2*C (p.1*p.2) (τ (p.1*p.2))) by
    conv_lhs => rw [fp]
    ring] at q
  change 1-p.2*C (p.1*p.2) (τ (p.1*p.2)) ≠ 0 at np
  rw [dp,mul_assoc,div_mul_eq_div_div_swap,q,kernel,sectionValue,add_div,
    mul_right_comm p.1, mul_div_cancel_right₀ _ np]

end
end MandelbrotArea.Diagonal

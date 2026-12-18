module

public import MandelbrotArea.DiagonalDivision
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
An implicit branch as a rational diagonal

If τ(x)=x C(x,τ(x)), the diagonal of the rational expression
A(zs,z)/((1-s C(zs,z)) D(zs,z)) is the series of
A/(D (1-x C_z)) evaluated on the branch. This is the extraction
underlying Furstenberg's formula.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Diagonal
noncomputable section

variable {C A D : Plane} {τ : ℂ → ℂ}

public lemma Poly.pivot (h : Poly C) : Poly (pivot C) :=
  one.sub (X.mul h.partials.2)

public lemma Poly.normal (h : Poly C) : Poly (normal C) :=
  one.sub (Y.mul (h.subst (X.mul Y) X))

public theorem Implicit.diagonal (h : Implicit C τ) (a : Poly A) (d : Poly D)
    (u : D 0 0 ≠ 0) (n : ℕ) :
    diag (fun z s ↦ A (z*s) z / (normal C z s * D (z*s) z)) n =
      coeff (fun x ↦ A x (τ x) / (pivot C x (τ x)*D x (τ x))) n := by
  obtain ⟨W,w,e⟩ := h.regular_part a.in_y d.in_y u
  have b : AnalyticAt ℂ (sectionValue A (fun x z ↦ pivot C x z * D x z) τ) 0 :=
    (a.along h.regular).fun_div ((h.polynomial.pivot.mul d).along h.regular)
      (by simp [h.zero,pivot,u])
  have v := h.polynomial.along h.regular
  have t : AnalyticAt ℂ (uncurry (fun z s ↦ z*W (z*s) z)) (0,0) :=
    analyticAt_fst.fun_mul (w.comp_of_eq
      ((analyticAt_fst.fun_mul analyticAt_snd).prod analyticAt_fst) (by simp))
  let R := sectionValue A (fun x z ↦ pivot C x z * D x z) τ
  let H := fun x ↦ C x (τ x)
  have sw : AnalyticAt ℂ (uncurry (fun z x ↦ W x z)) (0,0) :=
    w.comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl
  refine (diag_congr (F:=fun z s ↦ A (z*s) z / (normal C z s * D (z*s) z))
    (G:=fun z s ↦ kernel R H z s + z*W (z*s) z) e n).trans ?_
  rw [diag_add (kernel_analytic b v) t,above sw,add_zero,diag_kernel b v]
  rfl

public lemma pole (a d : ℂ) {b : ℂ} (v : b ≠ 0) (n : ℕ) :
    coeff (fun w ↦ a / (d*(b-w))) n = a/(d*b^(n+1)) := by
  let F := fun w ↦ (a/d)/(b-w)
  have f : AnalyticAt ℂ F 0 := analyticAt_const.fun_div
    (analyticAt_const.fun_sub analyticAt_id) (by simp [v])
  have e : (fun w ↦ a/(d*(b-w))) = F := funext fun w ↦ (div_div _ _ _).symm
  rw [e]
  induction n with
  | zero => rw [Reversion.zero]; simp [F,div_div]
  | succ n ih =>
    have g : AnalyticAt ℂ (fun w ↦ b⁻¹*F w) 0 := analyticAt_const.fun_mul f
    have q : F =ᶠ[𝓝 0] fun w ↦ (a/d)/b+w*(b⁻¹*F w) := by
      filter_upwards [eventually_ne_nhds v.symm] with w hw
      have u := sub_ne_zero.mpr (Ne.symm hw)
      unfold F
      field_simp
      ring
    have y : AnalyticAt ℂ (fun w ↦ w*(b⁻¹*F w)) 0 := analyticAt_id.fun_mul g
    rw [coeff_congr q,coeff_add analyticAt_const y,Reversion.shift g,Reversion.scale f,ih]
    have z : coeff (fun _ ↦ a/d/b) (n+1) = 0 := by simp [coeff,iteratedDeriv_const]
    rw [z,zero_add,pow_succ _ (n+1),mul_comm,← div_eq_mul_inv,div_div,mul_assoc]

public abbrev Triple := ℂ → ℂ → ℂ → ℂ

@[expose] public def diagonal (F : Triple) (n : ℕ) :=
  diag (fun z s ↦ coeff (F z s) n) n

@[expose] public def resolvent (C A D Φ : Plane) (z s w : ℂ) :=
  A (z*s) z / (normal C z s * D (z*s) z * (Φ (z*s) z-w))

public theorem Implicit.extract {Φ : Plane} (h : Implicit C τ)
    (a : Poly A) (d : Poly D) (u : D 0 0 ≠ 0) (b : Poly Φ) (v : Φ 0 0 ≠ 0) (n : ℕ) :
    Diagonal.diagonal (resolvent C A D Φ) n =
      coeff (fun x ↦ A x (τ x) /
        (pivot C x (τ x)*(D x (τ x)*Φ x (τ x)^(n+1)))) n := by
  have z := h.diagonal a (d.mul (b.pow (n+1))) (mul_ne_zero u (pow_ne_zero _ v)) n
  refine Eq.trans ?_ z
  apply diag_congr
  have t := (b.subst (Poly.X.mul Poly.Y) Poly.X).analytic 0 0
  filter_upwards [t.continuousAt.eventually_ne (y:=0) (by simpa using v)] with p hp
  simp only [uncurry]
  unfold resolvent
  change Φ (p.1*p.2) p.1 ≠ 0 at hp
  rw [pole _ _ hp,mul_assoc]

end
end MandelbrotArea.Diagonal

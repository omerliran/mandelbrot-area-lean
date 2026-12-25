module

public import MandelbrotArea.LocalZero
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Uniform isolation of high-order zeros by repeated Rolle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open Perturbation

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

/-- Vertical derivatives of a jointly analytic function. -/
@[expose] public def jet (n : ℕ) (P : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  iteratedDeriv n (fun t ↦ P (p.1,t)) p.2

public lemma jet_zero (P : ℂ × ℂ → ℂ) : jet 0 P = P := by
  ext p
  simp [jet]

public lemma jet_succ (n : ℕ) (P : ℂ × ℂ → ℂ) (x y : ℂ) :
    jet (n+1) P (x,y) = deriv (fun t ↦ jet n P (x,t)) y := by
  simp only [jet,iteratedDeriv_succ]

/-- All vertical derivatives are jointly holomorphic. -/
public theorem jet_analytic {p : ℂ × ℂ} (d : AnalyticAt ℂ P p) (n : ℕ) :
    AnalyticAt ℂ (jet n P) p := by
  induction n with
  | zero => rwa [jet_zero]
  | succ i ih =>
    let L := ContinuousLinearMap.apply ℂ ℂ ((0,1) : ℂ × ℂ)
    apply ((L.analyticAt _).comp ih.fderiv).congr
    filter_upwards [ih.eventually_analyticAt] with z t
    obtain ⟨x,y⟩ := z
    rw [jet_succ]
    exact (vertical t 1).trans (mul_one _)

public lemma jet_deriv (d : AnalyticAt ℂ P (x,y)) (n : ℕ) :
    HasDerivAt (fun t ↦ jet n P (x,t)) (jet (n+1) P (x,y)) y := by
  rw [jet_succ]
  have e : AnalyticAt ℂ (fun t ↦ jet n P (x,t)) y :=
    (jet_analytic d _).comp (analyticAt_const.prod analyticAt_id)
  exact e.differentiableAt.hasDerivAt

/-- Repeated Rolle on a real interval. At each step the zero at the
left endpoint persists and a second zero moves strictly inward. -/
private lemma repeated_rolle (F : ℕ → ℝ → ℝ)
    (d : ∀ i < m, ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (F i) (F (i+1) t) t)
    (v : ∀ i < m, F i 0 = 0) (e : F 0 1 = 0) :
    ∃ t ∈ Ioc (0:ℝ) 1, F m t = 0 := by
  suffices h : ∀ i ≤ m, ∃ t ∈ Ioc (0:ℝ) 1, F i t = 0 from h _ le_rfl
  intro i h
  induction i with
  | zero => exact ⟨1,⟨zero_lt_one,le_rfl⟩,e⟩
  | succ i ih =>
    obtain ⟨t,⟨p,q⟩,j⟩ := ih (Nat.le_of_succ_le h)
    have k := d i h
    obtain ⟨x,⟨r,s⟩,u⟩ := exists_hasDerivAt_eq_zero (f':=F (i+1)) p
      (show ContinuousOn (F i) (Icc 0 t) from fun z w ↦
        (k z ⟨w.1,w.2.trans q⟩).continuousAt.continuousWithinAt)
      ((v i h).trans j.symm) (fun z w ↦ k z ⟨w.1.le,w.2.le.trans q⟩)
    exact ⟨x,⟨r,s.le.trans q⟩,u⟩

/-- A divided difference criterion for uniqueness. Only a convex
vertical segment on which the last derivative remains in the same
open half-plane is needed. -/
public theorem vertical_unique (V : Set ℂ) (k : Convex ℝ V)
    (v : y ∈ V) (w : z ∈ V) (d : ∀ t ∈ V, AnalyticAt ℂ P (x,t))
    (p : ∀ t ∈ V, 0 < (jet m P (x,t) / a).re)
    (l : ∀ i < m, jet i P (x,y) = 0) (e : P (x,z) = 0) : y = z := by
  by_contra h
  let D := z-y
  have n : D ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  let L := fun t : ℂ ↦ y + t*D
  let F := fun (i : ℕ) (t : ℝ) ↦ (D^i * jet i P (x,L t) / (a*D^m)).re
  have u (t : ℝ) (m : t ∈ Icc (0:ℝ) 1) : L t ∈ V := by
    have j := k v w (sub_nonneg.mpr m.2) m.1 (sub_add_cancel (1:ℝ) t)
    have g : (1-t) • y + t • z = L t := by
      simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one,L,D]
      ring
    exact g ▸ j
  have b (i : ℕ) (_ : i < m) (t : ℝ) (q : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (F i) (F (i+1) t) t := by
    have g : HasDerivAt L D (t:ℂ) := by
      simpa only [one_mul,L] using ((hasDerivAt_id' (t:ℂ)).mul_const D).const_add y
    have b := (((jet_deriv (d _ (u t q)) i).comp (t:ℂ) g).const_mul (D^i)).div_const (a*D^m)
    apply HasDerivAt.real_of_complex (e:=fun s ↦ D^i * jet i P (x,L s)/(a*D^m))
    exact b.congr_deriv (by rw [pow_succ];ring)
  obtain ⟨t,m₀,h₀⟩ := repeated_rolle F b (fun i q ↦ by simp [F,L,l i q])
    (by simp [F,L,D,jet_zero,e])
  have r : D^m * jet m P (x,L t) / (a*D^m) = jet m P (x,L t)/a := by
    rw [mul_comm a,mul_div_mul_left _ _ (pow_ne_zero _ n)]
  exact (p _ (u t ⟨m₀.1.le,m₀.2⟩)).ne' ((congrArg Complex.re r).symm.trans h₀)

end
end MandelbrotArea.Periods.Parapuzzle

module

public import MandelbrotArea.AnalyticQuadrature
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Restriction of the integrand to a finite elementary expression
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

public lemma offset_number (k : ℕ) : Number (offset k) := by
  have q : Number 100 := by simpa using Number.int 100
  exact Number.three.add ((q.mul (.nat (3*k+1).factorial)).log (by positivity))

public lemma cut_number (k n : ℕ) : Number (cut k n) :=
  (((offset_number k).add (.nat n)).sub .half).exp

public lemma coord_formula (k : ℕ) : Formula (coord k) := Formula.id.log.sub (offset_number k)

public lemma wave_formula (k : ℕ) : Formula (wave k) :=
  Formula.id.mul (Formula.pi.mul (coord_formula k)).sin

variable {F G H : ℝ → ℝ}

namespace Extension
variable (d : Extension F)

public lemma kernel_formula : Formula d.kernel :=
  ((Formula.pi.mul (Formula.pi.mul (coord_formula _)).cos).mul
    ((d.form.comp (coord_formula _)).sub ((wave_formula _).pow 2)).exp).div (wave_formula _)

public lemma route_formula (q : Number s) :
    ∃ f, Formula f ∧ ∀ t : ℝ, d.route s t = f t := by
  have v : Formula (fun z ↦ (d.start:ℂ) + z/(1-z)) :=
    Formula.add (cut_number d.scale.k 0) (Formula.id.div (Formula.one.sub Formula.id))
  have u := (Formula.one.div ((Formula.one.sub Formula.id).pow 2)).mul
    (d.kernel_formula.comp (v.add (Formula.mul q Formula.i)))
  refine ⟨_,u,fun t ↦ ?_⟩
  rw [route,road,pt,weight,Complex.real_smul]
  push_cast
  rfl

public lemma side_formula :
    ∃ f, Formula f ∧ ∀ t : ℝ, d.side t = f t := by
  have v := ((Formula.two.mul Formula.id).sub Formula.one).mul Formula.i
  have u := Formula.two.mul (d.kernel_formula.comp (Formula.add (cut_number d.scale.k 0) v))
  refine ⟨_,u,fun t ↦ ?_⟩
  rw [side,wall,pt,Complex.real_smul]
  push_cast
  rfl

public theorem elementary : Elementary d.integrand := by
  obtain ⟨l,u,h⟩ := d.route_formula Number.one.neg
  obtain ⟨r,v,j⟩ := d.route_formula Number.one
  obtain ⟨w,p,q⟩ := d.side_formula
  have e := ((u.sub v).sub (Formula.i.mul p)).div (Formula.two.mul Formula.pi)
  refine ⟨_,e,fun t ↦ ?_⟩
  rw [integrand,integrandC,h,j,q]
  rw [show 2*(π:ℂ) = ↑(2*π:ℝ) by push_cast; rfl,Complex.div_ofReal_im]

end Extension

end
end MandelbrotArea.AnalyticSum

module

public import MandelbrotArea.MovingGermTube
public import MandelbrotArea.ReturnCharts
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
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Ray.Analytic.Holomorphic

/-!
# The two-parameter perturbation and its two prescribed endpoint families
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace OrbitPatch
open Renorm Renorm.Recurrence Extremal Motion
open Renorm.Visits.Punctures
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {F G : ℂ → ℂ → ℂ} {Y : ℂ × ℂ → ℂ} {P : ℂ → ℂ}

/-- The perturbation at a return of period n+1. The two parameters are
the coordinate along the marked path and the transverse displacement. -/
@[expose] public def perturb (H : ℂ → ℂ ≃ₜ ℂ) (c : ℂ) (n : ℕ)
    (p : ℂ × ℂ) (z : ℂ) :=
  family ((quad c)^[n+1]) H p.1 z +
    (1-p.1)*((quad (c+p.2))^[n+1] z - (quad c)^[n+1] z) + p.1*p.2

variable (d : Deformation ((quad c)^[n+1]) U w S r H)

public lemma central (H : ℂ → ℂ ≃ₜ ℂ) (c a : ℂ) (n : ℕ) :
    perturb H c n (a,0) = family ((quad c)^[n+1]) H a := by
  funext z
  simp only [perturb,add_zero,sub_self,mul_zero]

include d in
public lemma initial (t : ℂ) : perturb H c n (0,t) = (quad (c+t))^[n+1] := by
  funext z
  simp only [perturb,family,d.endpoints.1,sub_zero,one_mul,zero_mul,add_zero]
  ring

include d in
public lemma terminal (t : ℂ) : EqOn (perturb H c n (1,t)) (quad (w+t)) (H 1 '' S) := by
  intro z i
  simp only [perturb,family,d.endpoints.2 i,sub_self,zero_mul,add_zero,one_mul,quad]
  ring

include d in
public theorem perturb_analytic (q : QuadraticLike ((quad c)^[n+1]) U V)
    (p : (ℂ × ℂ) × ℂ) (m : (p.1.1,p.2) ∈ tube H r S) :
    AnalyticAt ℂ (uncurry (perturb H c n)) p := by
  have z : AnalyticAt ℂ (fun x : (ℂ × ℂ) × ℂ ↦ x.1.1) p :=
    analyticAt_fst.comp analyticAt_fst
  have y : AnalyticAt ℂ (fun x : (ℂ × ℂ) × ℂ ↦ x.1.2) p :=
    analyticAt_snd.comp analyticAt_fst
  have x := (holomorphic d q _ m).comp_of_eq (z.prod analyticAt_snd) rfl
  have b := (Trail.return_analytic (n+1) (c+p.1.2,p.2)).comp_of_eq
    ((analyticAt_const.fun_add y).prod analyticAt_snd) rfl
  have l := (iterate_entire c (n+1) p.2 (mem_univ _)).comp_of_eq analyticAt_snd
    (show p.2 = p.2 from rfl)
  exact (x.fun_add ((analyticAt_const.fun_sub z).fun_mul (b.fun_sub l))).fun_add (z.fun_mul y)

end OrbitPatch
end
end MandelbrotArea.Periods.Parapuzzle

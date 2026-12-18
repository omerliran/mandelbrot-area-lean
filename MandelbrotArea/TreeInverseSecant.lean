module

public import MandelbrotArea.TreeInverseSeparation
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The derivative secant across one circuit through the critical point
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open PowerSeries
local notation "cf" => PowerSeries.coeff
variable {F G : PowerSeries ℂ}

/-- Secants can be taken along two analytic paths, including paths
that meet with multiplicity. No punctured injectivity is required. -/
public lemma secants (v : AnalyticAt ℂ g 0) (d : AnalyticAt ℂ f 0)
    (e : AnalyticAt ℂ h 0) (b : f 0 = h 0) (j : ℕ) :
    ∃ U V : ℂ → ℂ, AnalyticAt ℂ U 0 ∧ AnalyticAt ℂ V 0 ∧
      U 0 = mulAt (g 0) (f 0) j ∧
      (∀ w, point (g w) (f w) j - point (g w) (h w) j = (f w-h w)*U w) ∧
      (∀ w, mulAt (g w) (f w) j - mulAt (g w) (h w) j = (f w-h w)*V w) := by
  induction j with
  | zero =>
    refine ⟨fun _ ↦ 1,fun _ ↦ 0,analyticAt_const,analyticAt_const,rfl,
      fun w ↦ (mul_one _).symm,fun w ↦ ?_⟩
    change (1:ℂ)-1 = _
    ring
  | succ j ih =>
    obtain ⟨U,V,u,t,q,p,r⟩ := ih
    obtain ⟨x,y⟩ := along v d j
    have z := (along v e j).1
    refine ⟨_,_,(x.fun_add z).fun_mul u,
      (analyticAt_const (v:=(2:ℂ))).fun_mul ((u.fun_mul y).fun_add (z.fun_mul t)),?_,?_,?_⟩
    · rw [q,mulAt_step,← b,two_mul]
    · intro w
      simp only [point_step,quad]
      linear_combination (point (g w) (f w) j + point (g w) (h w) j) * p w
    · intro w
      simp only [mulAt_step]
      linear_combination 2*mulAt (g w) (f w) j * p w + 2*point (g w) (h w) j * r w

public lemma through_zero {j : ℕ} (v : AnalyticAt ℂ g 0) (d : AnalyticAt ℂ f 0)
    (e : AnalyticAt ℂ h 0) (b : f 0 = h 0) (z : point (g 0) (f 0) j = 0) (l : ℕ) :
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V 0 ∧ V 0 = 2*mulAt (g 0) (f 0) j ^ 2*dyn (g 0) l ∧
    ∀ w, mulAt (g w) (f w) (l+(j+1)) - mulAt (g w) (h w) (l+(j+1)) =
      (f w-h w)*V w := by
  obtain ⟨U,V,u,t,q,p,r⟩ := secants v d e b j
  let A := fun w ↦ point (g w) (f w) (j+1)
  let B := fun w ↦ point (g w) (h w) (j+1)
  have x := (along v d (j+1)).1
  have y := (along v e (j+1)).1
  obtain ⟨_,W,_,t',_,_,r'⟩ := secants v x y (by rw [b]) l
  let R := fun w ↦ 2*(U w * mulAt (g w) (f w) j + point (g w) (h w) j * V w)
  have G : AnalyticAt ℂ R 0 := analyticAt_const.fun_mul
    ((u.fun_mul (along v d j).2).fun_add ((along v e j).1.fun_mul t))
  let S := fun w ↦ (point (g w) (f w) j + point (g w) (h w) j) * U w
  have H : AnalyticAt ℂ S 0 :=
    ((along v d j).1.fun_add (along v e j).1).fun_mul u
  refine ⟨_,(G.fun_mul (along v x l).2).fun_add
    ((H.fun_mul t').fun_mul (along v e (j+1)).2),?_,?_⟩
  · unfold R S
    rw [← b,q,point_step,z,quad]
    simp only [zero_pow (by decide : 2 ≠ 0),zero_add,zero_mul,add_zero,
      dyn,mulAt]
    ring
  · intro w
    have Rw : mulAt (g w) (f w) (j+1) - mulAt (g w) (h w) (j+1) =
        (f w-h w)*R w := by
      simp only [R,mulAt_step]
      linear_combination 2*mulAt (g w) (f w) j * p w + 2*point (g w) (h w) j * r w
    have Sw : A w - B w = (f w-h w)*S w := by
      simp only [A,B,S,point_step,quad]
      linear_combination (point (g w) (f w) j + point (g w) (h w) j) * p w
    have Hw := r' w
    change mulAt (g w) (A w) l - mulAt (g w) (B w) l = (A w-B w)*W w at Hw
    rw [Sw] at Hw
    rw [NeutralCycle.weight_add,NeutralCycle.weight_add _ (h w) l]
    change mulAt (g w) (A w) l * _ - mulAt (g w) (B w) l * _ =
      (f w-h w) * (R w * mulAt (g w) (A w) l + _)
    linear_combination mulAt (g w) (A w) l * Rw + mulAt (g w) (h w) (j+1) * Hw

end
end MandelbrotArea.Periods.Susceptibility

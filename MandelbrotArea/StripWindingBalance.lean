module

public import MandelbrotArea.StripWindingBasic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

public import Ray.Schwarz.Mobius
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Convex.Contractible

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Complex.AbsMax
public import Ray.Analytic.ConjConj
public import Mathlib.Topology.Piecewise

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

public import Ray.Schwarz.SchwarzPick

/-!
# Comparing the two logarithms of the chain rule
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U V W B D : Set ℂ} {a b c x y z w : ℂ} {r s t : ℝ} {P Q f g h φ ψ : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F H : ι → ℂ → ℂ}

  {R ε : ℝ} {C u v : ℂ → ℂ}

  {δ : ℝ} {A J : Set ℂ}

  {l h₀ α β : ℝ}

  {L₀ R₀ : ℂ}

  {k a₀ : ℝ}

  {p η : ℝ}

  {L₁ R₁ L₂ R₂ : ℂ} {q p₁ q₁ : ℝ}

  {Idx : Type} {𝒞 : Idx → ℂ → ℂ} {Rₛ eₛ : Idx → ℝ} {i j : Idx}


  {H₀ H₁ : ℂ → ℝ} {A₀ : ℂ}
  {J₀ Lₛ : ℂ → ℂ}

/-- Logarithmic discrepancy of the two derivatives of the chart identity. -/
@[expose] public def balance (L J D : ℂ → ℂ) (z : ℂ) : ℂ :=
  (L (D z) + Complex.log (deriv D z)) -
    (J (wind z) + turnRate*z + Complex.log turnRate)

public theorem balance_unit
    (l : Complex.exp (Lₛ (f z)) = deriv v (f z)) (j : Complex.exp (J₀ (wind z)) = deriv C (wind z))
    (a : deriv f z ∈ Complex.slitPlane)
    (b : deriv v (f z) * deriv f z = deriv C (wind z) * (wind z * turnRate)) :
    Complex.exp (balance Lₛ J₀ f z) = 1 := by
  unfold balance
  rw [Complex.exp_sub,div_eq_one_iff_eq (Complex.exp_ne_zero _),Complex.exp_add,Complex.exp_add,
    Complex.exp_add,l,j,Complex.exp_log (Complex.slitPlane_ne_zero a),Complex.exp_log turnRate_ne,
    b,mul_assoc]
  rfl

public theorem balance_cont
    (l : LogOf (band 1) (deriv v) Lₛ) (j : LogOf (ball 0 R) (deriv C) J₀)
    (a : deriv f z ∈ Complex.slitPlane) (b : AnalyticAt ℂ f z)
    (i : f z ∈ band 1) (m : wind z ∈ ball 0 R) :
    ContinuousAt (balance Lₛ J₀ f) z := by
  have lc := (l.cont.continuousAt ((band_open 1).mem_nhds i)).comp b.continuousAt
  have jc := (j.cont.continuousAt (isOpen_ball.mem_nhds m)).comp (wind_reg z).continuousAt
  exact (lc.add (b.deriv.continuousAt.clog a)).sub
    ((jc.add (continuousAt_const.mul continuousAt_id)).add continuousAt_const)

public theorem balance_change (z : ℂ) (l : f (z+1) = f z + (r:ℂ))
    (m : deriv f (z+1) = deriv f z)
    (e : balance Lₛ J₀ f (z+1) = balance Lₛ J₀ f z) :
    Lₛ (f z + (r:ℂ)) - Lₛ (f z) = turnRate := by
  have w : wind (z+1) = wind z := by simpa using wind_add z 1
  rw [balance,balance,l,m,w] at e
  linear_combination e

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface

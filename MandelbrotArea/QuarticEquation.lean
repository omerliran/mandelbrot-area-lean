module

public import MandelbrotArea.QuarticGeometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An Euler differential equation and its continuous boundary value
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta.Quartic.Zeta
noncomputable section

open ArithmeticTerm PureZeta MeasureTheory Periods PolynomialGrid
variable {D n m s E v u k : ℕ} {f g : ℕ → ℕ} {a : ℝ}

open Euler

namespace Data

variable (A : Data)

@[expose] public def coeff (x : Indices A.d) : ℂ := entry A.P x

public theorem good : Good A.coeff :=
  fun z h ↦ (A.absolute z fun i ↦ (h i).le).of_norm

public lemma cancel : Euler.weighted (A.P^power A.d) A.coeff = fun _ ↦ 1 := by
  ext x
  have r : (evalZ A.P x:ℂ) ≠ 0 := by exact_mod_cast (A.pos x).ne'
  simp only [Euler.weighted,coeff,entry,evalZ,map_pow,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_intCast,Int.cast_pow]
  unfold evalZ at r
  field_simp

public theorem equation (p : Op A.d) (e : p.symbol = A.P) (z : Point A.d)
    (g : openDisk z) : p.act^[power A.d] A.H z = ∏ i, (1-z i)⁻¹ := by
  change p.act^[power A.d] (Euler.series A.coeff) z = _
  rw [(p.iterate A.good _).2 z g,e,A.cancel,Euler.geometric g]

public theorem continuity :
    ContinuousOn A.H {z : Point A.d | ∀ i, ‖z i‖ ≤ 1} := by
  apply continuousOn_tsum (f := fun x z ↦ A.term z x) _ A.finite
    (fun x z h ↦ A.majorant z h x)
  intro x
  exact (continuous_const.mul (continuous_finsetProd _
    (fun i _ ↦ (continuous_apply i).pow (x i)))).continuousOn

public lemma unique_coefficients {u : Indices A.d → ℂ}
    (h : Euler.weighted (A.P^power A.d) u = fun _ ↦ 1) : u = A.coeff := by
  ext x
  have r : (evalZ (A.P^power A.d) x:ℂ) ≠ 0 := by
    have v := (A.pos x).ne'
    simp only [evalZ,map_pow,Int.cast_pow]
    exact pow_ne_zero _ (by exact_mod_cast v)
  exact mul_left_cancel₀ r (congrFun (h.trans A.cancel.symm) x)

end Data

public theorem equation_unweighted :
    ∃ p : Op radialData.d, p.symbol.totalDegree ≤ 4 ∧
      (∀ z, openDisk z → p.act^[power radialData.d] radialData.H z = ∏ i, (1-z i)⁻¹) ∧
      ContinuousOn radialData.H {z : Point radialData.d | ∀ i, ‖z i‖ ≤ 1} ∧
      (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = -radialData.H 1 := by
  obtain ⟨p,h⟩ := realize radialData.P
  exact ⟨p,h ▸ radialData.quartic,radialData.equation p h,radialData.continuity,unweighted⟩

end
end MandelbrotArea.LatticeTheta.Quartic.Zeta

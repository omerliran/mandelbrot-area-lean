module

public import MandelbrotArea.SurgerySingleDeepReturn
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A new preimage at twice the return time
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace SingleDeep

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Ramified.Landing.FullPull


public theorem return_to (s : c ∉ attracting) (p : 0 < r)
    (h : (quad c)^[j] y = 0) (a : dist y c ≤ r^2)
    (u : ∀ i < j, 32*r ≤ ‖critical i c‖) (b : dist x c ≤ r^2) :
    ∃ z, (quad c)^[j+1] z = x ∧ dist z c ≤ 41*r^2 := by
  obtain ⟨g,G,o⟩ := land (by positivity : 0 < 32*r) h
    (fun i t ↦ by rw [dist_zero_right]; exact u i t)
  obtain ⟨w,e⟩ := IsAlgClosed.exists_pow_nat_eq (x-c) (by decide : 0 < 2)
  have l : ‖w‖ ≤ r := by
    apply le_of_sq_le_sq _ p.le
    rw [← norm_pow,e,← dist_eq_norm]
    exact b
  let v := w/(32*r:ℝ)
  have d : dist v 0 ≤ 1/32 := by
    unfold v
    rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      div_le_iff₀ (by positivity)]
    linarith only [l]
  have t : v ∈ disk := mem_ball.mpr (by linarith only [d])
  refine ⟨g v,?_,?_⟩
  · rw [iterate_succ_apply',G.solves v t,zero_add]
    unfold v
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by positivity)),quad,e,sub_add_cancel]
  have f := (physical_growth G.ana G.inj (z:=v) (by linarith only [d])).1
  have k := size s p G (by rwa [o])
  rw [o] at f
  linarith only [f,k,a,dist_triangle (g v) y c,mul_le_mul_of_nonneg_right d
    (norm_nonneg (deriv g 0))]

public theorem duplicate (s : c ∉ attracting) (p : 0 < r)
    (h : (quad c)^[j] y = 0) (a : dist y c ≤ r^2)
    (u : ∀ z, Earlier c j z → 10^126*r^2 ≤ dist z c) :
    ∃ z, (quad c)^[2*j+1] z = 0 ∧ dist z c ≤ 41*r^2 := by
  obtain ⟨z,b,e⟩ := return_to s p h a (fun _ t ↦ earlier_clear s p u t) a
  exact ⟨z,by rw [show 2*j+1=j+(j+1) by omega,iterate_add_apply,b,h],e⟩

end SingleDeep

end
end MandelbrotArea.Periods.Surgery

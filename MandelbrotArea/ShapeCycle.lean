module

public import MandelbrotArea.ShapeModel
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
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
The multiplier parametrization in the scaled coordinates
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

@[expose] public def base (H : ↑components) (w : ℂ) := coord H (Dirichlet.g H w)
@[expose] public def mark (H : ↑components) (w : ℂ) :=
  phase H (Dirichlet.g H w) ((inverseBranch (central H)).p w)

public lemma base_zero (H : ↑components) : base H 0 = 0 := by
  rw [base,Dirichlet.g,(inverseBranch _).center,coord,sub_self,zero_mul]

public lemma mark_zero (H : ↑components) : mark H 0 = 0 := by
  rw [mark,phase,(inverseBranch _).marked,mul_zero]

public lemma base_analytic (H : ↑components) :
    AnalyticOnNhd ℂ (base H) (ball 0 1) := fun w v ↦
  (((inverseBranch (central H)).analytic w v).sub analyticAt_const).mul analyticAt_const

public lemma mark_analytic (H : ↑components) :
    AnalyticOnNhd ℂ (mark H) (ball 0 1) := fun w v ↦
  ((dyn_analytic _ (period H-1)).comp ((inverseBranch (central H)).analytic w v)).mul
    ((inverseBranch (central H)).cycle w v)

namespace Model
variable (hyp : Model H 5 ε)
include hyp

public lemma at_cycle (k : w ∈ ball (0:ℂ) 1) (u : ‖base H w‖ ≤ 5)
    (v : ‖mark H w‖ ≤ 5) :
    ‖mark H w - mark H w^2 - base H w/2‖ ≤ ε ∧ ‖w-2*mark H w‖ ≤ ε := by
  let a := inverseBranch (central H)
  obtain ⟨f,b⟩ := a.multiplier k
  have e : index (central H) + 1 = period H := by
    rw [index,central_spec,Nat.sub_add_cancel (period_pos H)]
  have d : (quad (Dirichlet.g H w))^[period H] (a.p w) = a.p w := by
    rw [← e]
    exact f.fix
  have q : mulAt (Dirichlet.g H w) (a.p w) (period H) = w := by
    rw [← e]; exact b
  have r := hyp.approx (Dirichlet.g H w) u (a.p w) v
  rw [d,q] at r
  exact r

public lemma better (l : ε ≤ 1/8) (k : w ∈ ball (0:ℂ) 1)
    (u : ‖base H w‖ ≤ 5) (v : ‖mark H w‖ ≤ 1) :
    ‖base H w‖ < 5 ∧ ‖mark H w‖ < 1 := by
  obtain ⟨e,f⟩ := hyp.at_cycle k u (by linarith)
  have j := norm_sub_norm_le (2*mark H w) w
  rw [norm_mul,Complex.norm_two,norm_sub_rev] at j
  refine ⟨?_,by linarith only [j,f,l,mem_ball_zero_iff.mp k]⟩
  have t := norm_sub_norm_le (base H w/2) (mark H w-mark H w^2)
  rw [norm_div,Complex.norm_two,norm_sub_rev (base H w/2)] at t
  have z := norm_sub_le (mark H w) (mark H w^2)
  rw [norm_pow] at z
  linarith only [e,t,z,v,l,pow_le_one₀ (norm_nonneg _) v (n:=2)]

end Model

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits

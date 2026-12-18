module

public import MandelbrotArea.PerturbBlock
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Analytic deformations and the finite orbit region
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

public structure Deformation (T : ℂ → ℂ × ℂ → ℂ) : Prop where
  small : ∀ e, ‖e‖ ≤ 1 → Small (T e)
  analytic : ∀ e, ‖e‖ ≤ 1 → ∀ a, ‖a‖ ≤ 128 → ∀ b, ‖b‖ ≤ 128 →
    AnalyticAt ℂ (uncurry T) (e,a,b)

@[expose] public def orbitAt (T : ℂ → ℂ × ℂ → ℂ) (i : ℕ) (p : ℂ × ℂ × ℂ) :=
  (act (T p.1) p.2.1)^[i] p.2.2

@[expose] public def multiplier (T : ℂ → ℂ × ℂ → ℂ) (k : ℕ) (p : ℂ × ℂ × ℂ) :=
  mult (T p.1) k p.2.1 p.2.2

@[expose] public def system (T : ℂ → ℂ × ℂ → ℂ) (k : ℕ) (p : ℂ × ℂ × ℂ) :=
  (p.1,equations (T p.1) k p.2)

@[expose] public def cycle (T : ℂ → ℂ × ℂ → ℂ) (k : ℕ) (p : ℂ × ℂ × ℂ) :=
  (p.1,p.2.1,residual (T p.1) k p.2)

public structure Stays (T : ℂ → ℂ × ℂ → ℂ) (k : ℕ) (p : ℂ × ℂ × ℂ) : Prop where
  disk : ‖p.1‖ ≤ 1
  param : ‖p.2.1‖ ≤ 5
  iter : ∀ i ≤ k, ‖orbitAt T i p‖ ≤ 5

public lemma orbit_succ (T : ℂ → ℂ × ℂ → ℂ) (k : ℕ) (p : ℂ × ℂ × ℂ) :
    orbitAt T (k+1) p = T p.1 (p.2.1,(orbitAt T k p)^2) := iterate_succ_apply' _ _ _

namespace Deformation
variable (d : Deformation T)
include d

public lemma iterate (h : Stays T k p) (l : i ≤ k+1) : AnalyticAt ℂ (orbitAt T i) p := by
  induction i with
  | zero => exact analyticAt_snd.comp analyticAt_snd
  | succ i ih =>
    have b : AnalyticAt ℂ (fun z : ℂ × ℂ × ℂ ↦ (z.1,z.2.1,orbitAt T i z ^ 2)) p :=
      analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod ((ih (by omega)).pow 2))
    have g := d.analytic _ h.disk _ (h.param.trans (by norm_num)) (orbitAt T i p^2)
      (by rw [norm_pow];nlinarith only [h.iter i (by omega),norm_nonneg (orbitAt T i p)])
    rw [show orbitAt T (i+1) = (uncurry T) ∘
      (fun z : ℂ × ℂ × ℂ ↦ (z.1,z.2.1,orbitAt T i z ^ 2)) from funext (orbit_succ T i)]
    exact g.comp_of_eq b rfl

public lemma weight (h : Stays T k p) : AnalyticAt ℂ (multiplier T k) p := by
  let f := fun z : ℂ × ℂ ↦ (act (T z.1) z.2)^[k]
  let A := fun z : (ℂ × ℂ) × ℂ ↦ (z.1.1,z.1.2,z.2)
  let B := fun z : ℂ × ℂ × ℂ ↦ ((z.1,z.2.1),z.2.2)
  have a : AnalyticAt ℂ A (B p) :=
    (analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have b : AnalyticAt ℂ B p := (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod
    (analyticAt_snd.comp analyticAt_snd)
  have u : AnalyticAt ℂ (uncurry f) (B p) :=
    (d.iterate h (Nat.le_succ _)).comp_of_eq a rfl
  exact u.deriv2.comp_of_eq b rfl

public lemma diff (h : Stays T k p) :
    AnalyticAt ℂ (fun z : ℂ × ℂ × ℂ ↦ residual (T z.1) k z.2) p :=
  (d.iterate h (Nat.le_succ _)).sub (analyticAt_snd.comp analyticAt_snd)

public lemma analytic_system (h : Stays T k p) : AnalyticAt ℂ (system T k) p :=
  analyticAt_fst.prod ((d.diff h).prod (d.weight h))

end Deformation

end
end MandelbrotArea.Periods.Perturbation

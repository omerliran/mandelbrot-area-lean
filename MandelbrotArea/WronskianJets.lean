module

public import MandelbrotArea.LogJet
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
# The two-row Wronskian divided by the two function values
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Cartan
noncomputable section


variable {z w : ℂ} {r R d t B x M P : ℝ} {f g h F G H : ℂ → ℂ}

open Complex (exp)

public structure LogPair (F f : ℂ → ℂ) : Prop where
  fun_ana : AnalyticOnNhd ℂ F (ball 0 2)
  log_ana : AnalyticOnNhd ℂ f (ball 0 2)
  base : f 0 = 0
  eq : ∀ z ∈ ball (0:ℂ) 2, F z = exp (f z)

public lemma logPair (u : AnalyticOnNhd ℂ F (ball 0 2))
    (v : ∀ z ∈ ball (0:ℂ) 2, F z ≠ 0) (m : F 0 = 1) : ∃ f, LogPair F f := by
  obtain ⟨g,t,_,a⟩ := u.exists_log v
  refine ⟨fun z ↦ g z-g 0,u,t.fun_sub analyticOnNhd_const,sub_self _,fun z b ↦ ?_⟩
  rw [Complex.exp_sub,← a _ (mem_ball_self (by norm_num : (0:ℝ) < 2)),m,div_one,← a z b]

@[expose] public def wr (F G : ℂ → ℂ) (z : ℂ) :=
  deriv F z * deriv (deriv G) z - deriv (deriv F) z * deriv G z

namespace LogPair
variable (a : LogPair F f)
include a

public lemma zero : F 0 = 1 := by
  rw [a.eq _ (mem_ball_self (by norm_num : (0:ℝ) < 2)),a.base,Complex.exp_zero]

public lemma nz (v : z ∈ ball (0:ℂ) 2) : F z ≠ 0 :=
  (a.eq _ v).symm ▸ Complex.exp_ne_zero _

public lemma first (v : z ∈ ball (0:ℂ) 2) : deriv F z = F z * deriv f z := by
  have k := (a.log_ana z v).differentiableAt.hasDerivAt.cexp.congr_of_eventuallyEq
    (show F =ᶠ[𝓝 z] fun w ↦ exp (f w) from (isOpen_ball.eventually_mem v).mono a.eq)
  rw [k.deriv,← a.eq _ v]

public lemma second (v : z ∈ ball (0:ℂ) 2) :
    deriv (deriv F) z = F z * (deriv (deriv f) z + (deriv f z)^2) := by
  have m : deriv F =ᶠ[𝓝 z] fun w ↦ F w * deriv f w :=
    (isOpen_ball.eventually_mem v).mono (fun _ b ↦ a.first b)
  rw [m.deriv_eq,((a.fun_ana _ v).differentiableAt.hasDerivAt.fun_mul
    (a.log_ana _ v).deriv.differentiableAt.hasDerivAt).deriv,a.first v]
  ring

public lemma scale (v : z ∈ ball (0:ℂ) 2) (l : 1 ≤ P) (t : Jet f z P) :
    ‖deriv F z‖ ≤ ‖F z‖ * P ∧ ‖deriv (deriv F) z‖ ≤ ‖F z‖ * (2*P^2) := by
  rw [a.second v,a.first v,norm_mul,norm_mul]
  refine ⟨mul_le_mul_of_nonneg_left t.first (norm_nonneg _),mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans ?_) (norm_nonneg _)⟩
  rw [norm_pow]
  nlinarith only [l,t.second,pow_le_pow_left₀ (norm_nonneg _) t.first 2]

public theorem bound (b : LogPair G g) (v : z ∈ ball (0:ℂ) 2)
    (l : 1 ≤ P) (t : Jet f z P) (y : Jet g z P) :
    ‖wr F G z‖ ≤ 4*P^3 * (‖F z‖*‖G z‖) := by
  obtain ⟨u,h⟩ := a.scale v l t
  obtain ⟨s,w⟩ := b.scale v l y
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul u w (norm_nonneg _) ((norm_nonneg _).trans u))
    (mul_le_mul h s (norm_nonneg _) ((norm_nonneg _).trans h))).trans_eq (by ring)

end LogPair

end
end MandelbrotArea.Cartan

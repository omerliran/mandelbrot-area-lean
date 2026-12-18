module

public import MandelbrotArea.ShapeTrap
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
import Ray.Mandelbrot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Compact sets defined by bounded rescaled critical returns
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

@[expose] public def sample (H : ↑components) (j : ℕ) (x : ℂ) :=
  phase H x ((quad x)^[period H*j] 0)

public lemma sample_analytic (H : ↑components) (j : ℕ) (x : ℂ) :
    AnalyticAt ℂ (sample H j) x := by
  have m : sample H j = returnValue H j ∘ project H := by
    ext y : 1
    rw [comp_apply,returnValue,lift_project,sample]
  rw [m]
  exact (zero_analytic _ _ _).comp ((show Differentiable ℂ (project H) from fun z ↦
    (project_deriv H z).differentiableAt).analyticAt x)

public lemma sample_zero (H : ↑components) (x : ℂ) : sample H 0 x = 0 := by
  simp [sample,phase]

@[expose] public def boundedReturns (H : ↑components) : Set ℂ :=
  {x | ‖project H x‖ ≤ 4 ∧ ∀ j, ‖sample H j x‖ ≤ 4}

@[expose] public def domain (H : ↑components) : Set ℂ := lift H ⁻¹' boundedReturns H

public lemma boundedReturns_closed (H : ↑components) : IsClosed (boundedReturns H) := by
  have p : Continuous (project H) :=
    continuous_iff_continuousAt.mpr fun x ↦ (project_deriv H x).continuousAt
  simp only [boundedReturns,ofPred_and,ofPred_forall]
  exact (isClosed_le p.norm continuous_const).inter (isClosed_iInter fun i ↦ isClosed_le
    (continuous_iff_continuousAt.mpr fun z ↦ (sample_analytic H i z).continuousAt).norm
    continuous_const)

public lemma domain_closed (H : ↑components) : IsClosed (domain H) :=
  (boundedReturns_closed H).preimage (continuous_iff_continuousAt.mpr fun z ↦
    (lift_analytic H z).continuousAt)

public lemma domain_bounded (H : ↑components) : domain H ⊆ closedBall 0 4 := by
  intro s u
  have v : lift H s ∈ boundedReturns H := u
  rw [mem_closedBall_zero_iff,← project_lift H s]
  exact v.1

public lemma domain_compact (H : ↑components) : IsCompact (domain H) :=
  (isCompact_closedBall _ _).of_isClosed_subset (domain_closed H) (domain_bounded H)

public lemma boundedReturns_to_M (m : Step H 4 ε) (b : x ∈ boundedReturns H) : x ∈ M := by
  have d := norm_pos_iff.mpr (m.regular _ b.1)
  rw [M_eq_multibrot,← mandelbrot_eq_multibrot]
  change ¬Tendsto (fun n ↦ ‖(quad x)^[n] x‖) atTop atTop
  intro t
  obtain ⟨N,u⟩ := eventually_atTop.mp (t.eventually
    (eventually_gt_atTop (4 / ‖dyn x (period H-1)‖)))
  obtain ⟨j,f⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos (period_pos H) (Nat.succ_pos N)).ne'
  have z := Nat.le_mul_of_pos_left (N+1) (period_pos H)
  rw [f] at z
  have q := b.2 (N+1)
  rw [sample,phase,norm_mul,f,zero_start,critical_eq,mul_comm] at q
  exact (u j (Nat.le_of_succ_le_succ z)).not_ge ((le_div_iff₀ d).mpr q)

public lemma inside_bound (m : Step H 4 (1/4)) (b : x ∈ boundedReturns H) :
    ‖project H x‖ ≤ 13/4 ∧ ∀ j, ‖sample H j x‖ ≤ 3 := by
  have a (j : ℕ) :
      ‖sample H (j+1) x - ((sample H j x)^2+project H x)‖ ≤ 1/4 := by
    rw [sample,Nat.mul_succ,Nat.add_comm,iterate_add_apply]
    exact m.approx _ b.1 _ (b.2 j)
  have f (j : ℕ) : ‖sample H j x‖ ≤ 3 := by
    let z := sample H j x
    have v := norm_sub_norm_le (z^2+project H x) (sample H (j+1) x)
    rw [norm_sub_rev] at v
    have h := norm_sub_norm_le (z^2) (-project H x)
    rw [norm_pow,norm_neg,sub_neg_eq_add] at h
    unfold z at v h
    nlinarith only [h,v,a j,b.2 (j+1),b.1]
  have e := a 0
  rw [sample_zero,zero_pow (by decide : 2 ≠ 0),zero_add (project H x),norm_sub_rev] at e
  exact ⟨by linarith only [e,f (0+1),norm_sub_norm_le (project H x) (sample H (0+1) x)],f⟩

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits

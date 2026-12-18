module

public import MandelbrotArea.ShapeConjugacy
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
A finite trapping criterion for each attracting model parameter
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

public lemma cycle_small (h : Attracts a z k) (j : ℕ) : ‖(quad a)^[j] z‖ ≤ 2 := by
  by_contra! e
  have t := (iterate_entire a j _ (mem_univ z)).continuousAt.norm.eventually (lt_mem_nhds e)
  obtain ⟨r,p,u⟩ := Metric.eventually_nhds_iff.mp t
  obtain ⟨μ,f,m⟩ := h.derivative
  obtain ⟨i,b⟩ := critical_approach h.fix f m p
  have g := u (mem_ball.mp b)
  have v := critical_bound h.mem (j+i)
  rw [critical_eq,iterate_add_apply] at v
  exact v.not_gt g

public lemma cycle_disk (h : Attracts a z k) :
    ∃ d : ℝ, 0 < d ∧ ∀ y ∈ closedBall z d, ∀ i ≤ k, ‖(quad a)^[i] y‖ ≤ 3 := by
  have q : ∀ᶠ y in 𝓝 z, ∀ i ∈ Iic k, ‖(quad a)^[i] y‖ ≤ 3 := by
    rw [eventually_all_finite (finite_Iic k)]
    intro i _
    exact (iterate_entire a i _ (mem_univ z)).continuousAt.norm.eventually
      (ge_mem_nhds ((cycle_small h i).trans_lt (by norm_num)))
  exact nhds_basis_closedBall.eventually_iff.mp q

public structure Entry (a z : ℂ) (k n : ℕ) (r ε : ℝ) : Prop where
  period_pos : 0 < k
  radius : 0 < r
  accuracy : 0 < ε
  small : ε ≤ 1
  enters : dist ((quad a)^[n] 0) z ≤ r-ε
  earlier : ∀ y ∈ closedBall z r, ∀ i, 0 < i → i < k → ε < ‖(quad a)^[i] y - y‖
  stays : ∀ y ∈ closedBall z r, ∀ i ≤ k, ‖(quad a)^[i] y‖ ≤ 3
  trap : ∀ y ∈ closedBall z r, dist ((quad a)^[k] y) z ≤ r-3*ε
  fixed : (quad a)^[k] z = z

public theorem entry (h : a ∈ layer k) : ∃ z n r ε, Entry a z k n r ε := by
  obtain ⟨z,p⟩ := mem_test.mp h.1
  have g (i : ℕ) (t : 0 < i) (b : i < k) : (quad a)^[i] z ≠ z := by
    intro e
    have y := (show IsPeriodicPt (quad a) i z from e).minimalPeriod_le t
    rw [layer_minimal h p] at y
    omega
  obtain ⟨d,o,u⟩ := margin g
  obtain ⟨b,l,w⟩ := cycle_disk p
  obtain ⟨r,η,t,s,q,v,m⟩ := small_trap p (lt_min o l)
  obtain ⟨μ,f,c⟩ := p.derivative
  obtain ⟨i,j⟩ := critical_approach p.fix f c (half_pos t)
  let ε := min 1 (min η (r/2))
  have g₁ : 0 < ε := by unfold ε; positivity
  have e : ε ≤ η ∧ ε ≤ r/2 := le_min_iff.mp (min_le_right _ _)
  refine ⟨z,i+1,r,ε,p.pos,t,g₁,min_le_left _ _,?_,?_,?_,?_,p.fix⟩
  · rw [zero_start,critical_eq]
    linarith only [mem_ball.mp j,e.2]
  · intro y hy j a b
    exact (e.1.trans (v.trans (min_le_left _ _))).trans_lt (u _ (mem_closedBall_self o.le)
      _ (closedBall_subset_closedBall (le_min_iff.mp s).1 hy) j a b)
  · exact fun _ hy ↦ w _ (closedBall_subset_closedBall (le_min_iff.mp s).2 hy)
  · exact fun y hy ↦ (m _ hy).trans (by linarith only [e.1])

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits

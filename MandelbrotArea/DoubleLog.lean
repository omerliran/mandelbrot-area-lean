module

public import MandelbrotArea.DoublingGap
public import MandelbrotArea.AllReturnGaps
public import MandelbrotArea.LinearBridge
public import MandelbrotArea.LevelComparison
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
The logarithm of the second critical return test

Its regular preimages of one necessarily correspond to the chosen
preimage branch. Other preimages of one have vanishing derivative.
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

open LevelLog Schottky
open Complex (exp)
namespace Double
variable {h F : ℂ → ℂ} {d M : ℝ}

public structure Setting (a : ℂ) (R : ℝ) (n : ℕ) (g : ℂ → ℂ) : Prop where
  pos : 0 < R
  free : clear a (2*R) n
  pull : Pull a (2*R) n g
  base : g a = a

public structure Test (a : ℂ) (R : ℝ) (n : ℕ) (g f : ℂ → ℂ) : Prop
    extends Setting a R n g where
  ana : AnalyticOnNhd ℂ f (ball a (2*R))
  trace : ∀ v ∈ ball a (2*R), exp (f v) = second n g v

public theorem make (p : 0 < R) (u : clear a (2*R) n)
    (hit : critical n a = 0) (v : ∀ G : ↑components,
      period G = 2*(n+1) → (central G).val ∉ ball a (2*R)) :
    ∃ g f, Test a R n g f := by
  obtain ⟨g,t,e⟩ := moving u le_rfl ((critical_eq _ _).symm.trans hit) (by positivity)
  have y : AnalyticOnNhd ℂ (second n g) (ball a (2*R)) := fun _ ↦ second_analytic t
  obtain ⟨f,b,_,l⟩ := y.exists_log (by
    intro x hx eq
    obtain ⟨G,rfl,r⟩ := second_exact u t hx eq
    exact v _ r hx)
  exact ⟨g,f,⟨p,u,t,e⟩,b,fun _ j ↦ (l _ j).symm⟩

namespace Setting
variable (s : Setting a R n g)
include s

public lemma inner : closedBall a R ⊆ ball a (2*R) := closedBall_subset_ball (by linarith [s.pos])

public lemma at_center (e : g x = x) (b : x ∈ ball a (2*R)) : critical n x = 0 :=
  (meet e n).symm.trans (s.pull.ends _ b)

end Setting

namespace Test
variable (s : Test a R n g f)
include s

public lemma contact (e : g x = x) (b : x ∈ ball a (2*R)) : exp (f x) = 1 :=
  (s.trace _ b).trans ((second_hit s.pull b).mpr (s.at_center e b))

public lemma starts : (f a).re = 0 :=
  real_zero (s.contact s.base (mem_ball_self (by linarith [s.pos])))

public lemma slope_at (u : x ∈ ball a (2*R)) (e : exp (f x) = 1) :
    deriv (second n g) x = deriv f x := by
  have t := (((s.ana x u).differentiableAt.hasDerivAt.cexp).congr_of_eventuallyEq
    (show second n g =ᶠ[𝓝 x] fun v ↦ exp (f v) from
      (isOpen_ball.eventually_mem u).mono (fun _ q ↦ (s.trace _ q).symm))).deriv
  rwa [e,one_mul] at t

public lemma on_branch (u : x ∈ ball a (2*R)) (e : exp (f x) = 1)
    (v : 0 < ‖deriv f x‖) : g x = x := by
  have d := (second_hit s.pull u).mp ((s.trace _ u).symm.trans e)
  have k := s.slope_at u e
  have y : AnalyticAt ℂ (fun t ↦ secant t t (g t) n) x :=
    (ReturnJet.quotients analyticAt_id analyticAt_id (s.pull.ana x u) n).1
  have b := ReturnJet.secant_id x x (g x) n
  rw [(state _ _ _).1,(state _ _ _).1,s.pull.ends _ u,sub_zero,← critical_eq,d] at b
  by_contra j
  have r := (mul_eq_zero.mp b.symm).resolve_right (sub_ne_zero.mpr (Ne.symm j))
  unfold second at k
  rw [(((critical_entire n x).hasDerivAt.fun_mul
    y.differentiableAt.hasDerivAt).const_add 1).deriv,r,d,zero_mul,mul_zero,add_zero] at k
  exact norm_pos_iff.mp v k.symm

public lemma jacobian (u : x ∈ ball a (2*R)) (e : g x = x) :
    ‖centerDerivative x n‖ = 2*‖deriv f x‖ := by
  rw [← second_slope s.pull u e (s.at_center e u),s.slope_at u (s.contact e u),
    norm_mul,Complex.norm_two]

end Test

end Double

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits

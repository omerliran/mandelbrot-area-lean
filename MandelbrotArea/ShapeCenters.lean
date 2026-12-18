module

public import MandelbrotArea.ShapeZero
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
All fixed center patterns recur around isolated components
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

public theorem centers_near (v : FirstHit a n) (o : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ↑components} {R : ℝ}, Window H R →
      B ≤ R*jac H → ∃ G : ↑components, period G = period H*(n+1) ∧
        dist (project H (central G)) a < δ := by
  have y (i : ℕ) (p : 0 < i) (b : i < n+1) : (quad a)^[i] 0 ≠ 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    rw [zero_start]
    exact v.earlier _ (Nat.lt_of_succ_lt_succ b)
  obtain ⟨d,h,t⟩ := margin y
  obtain ⟨r,T,p,l,m,j⟩ := slope_ball v.hit (lt_min h (half_pos o))
  obtain ⟨u,g⟩ := le_min_iff.mp l
  let L := ‖a‖ + r
  let ε := min d (T/3)
  have q : 0 < L := by unfold L; positivity
  have f : 0 < ε := by unfold ε; positivity
  have e : ε ≤ T/3 := min_le_right _ _
  have k (z) (w : z ∈ closedBall a r) : ‖z‖ ≤ L := by
    have b := mem_closedBall.mp w
    rw [dist_eq_norm] at b
    unfold L
    linarith only [b,norm_sub_norm_le z a]
  obtain ⟨B,β,s⟩ := blocks q (n+1) f
  refine ⟨B,β,?_⟩
  intro H R W C
  have U := s W C
  have A := zero_approx U (k a (mem_closedBall_self p.le))
  rw [v.hit] at A
  obtain ⟨x,b,r₀⟩ := cover p (fun z _ ↦ zero_analytic H (n+1) z)
    (show 0 < T/2 by positivity) (mem_ball_self p)
    (A.trans_lt (by linarith only [e,m])) (by
      intro z hz
      rw [sub_zero]
      have D := norm_sub_norm_le (critical n z) (returnValue H (n+1) z)
      rw [norm_sub_rev] at D
      linarith only [m,e,D,j z hz,zero_approx U (k z (sphere_subset_closedBall hz))])
  have D (i) (y : 0 < i) (w : i < n+1) : ε < ‖(quad x)^[i] 0‖ := by
    have E := t x (closedBall_subset_closedBall u b) 0 (mem_closedBall_self h.le) i y w
    rw [sub_zero] at E
    exact (min_le_left _ _).trans_lt E
  obtain ⟨G,b₁,b₂⟩ := label U (Nat.succ_pos n) (k x b) D r₀
  exact ⟨G,b₁,by rw [b₂,project_lift]; linarith only [g,o,mem_closedBall.mp b]⟩

public theorem pattern (G : ↑components) (o : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ↑components} {R : ℝ}, Window H R →
      B ≤ R*jac H → ∃ U : ↑components, period U = period H*period G ∧
        dist (project H (central U)) (central G).val < δ := by
  have t := centers_near (central_hit G) o
  rwa [Nat.sub_add_cancel (period_pos G)] at t

public theorem double_center (o : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ↑components} {R : ℝ}, Window H R →
      B ≤ R*jac H → ∃ G : ↑components, period G = 2*period H ∧
        ‖coord H (central G)+2‖ < δ := by
  have u : FirstHit (-1) 1 := by
    refine ⟨by norm_num [critical],?_⟩
    intro i l
    rw [show i = 0 by omega]
    norm_num [critical]
  obtain ⟨B,p,y⟩ := centers_near u (half_pos o)
  refine ⟨B,p,?_⟩
  intro H R v t
  obtain ⟨G,h,b⟩ := y v t
  refine ⟨G,by rw [h,mul_comm],?_⟩
  rw [dist_eq_norm,project] at b
  rw [show coord H (central G)+2 = 2*(coord H (central G)/2 - (-1)) by ring,
    norm_mul,Complex.norm_two]
  linarith only [b]

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits

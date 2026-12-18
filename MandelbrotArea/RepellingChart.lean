module

public import MandelbrotArea.CrossingBudget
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
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Iterated inverse charts at a repelling point

Choose a fixed multiple of the period with inverse contraction at most
one half. Every smaller ball works for every number of repetitions.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Separation
noncomputable section


variable {ι : Type} {A B D S K U V : Set ℂ} {p b x y z c : ℂ}
variable {f g : ℂ → ℂ} {r R ε : ℝ} {a d e : ℂ × ℂ}


variable {L N n i j k m : ℕ} {w : ℕ → ℂ}

open Julia Expansion

public structure Chart (c p : ℂ) (m : ℕ) (R : ℝ) (g : ℂ → ℂ) : Prop where
  pos : 0 < R
  analytic : AnalyticOnNhd ℂ g (ball p R)
  center : g p = p
  right : ∀ z ∈ ball p R, (quad c)^[m] (g z) = z
  shrink : ∀ z ∈ ball p R, dist (g z) p ≤ 1/2*dist z p

public theorem chart_at (w : point c p m = p) (d : 2 < ‖mulAt c p m‖) :
    ∃ R g, Chart c p m R g := by
  let F := (quad c)^[m]
  have y : 2 < ‖secant c p p m‖ := by rwa [secant_diag]
  have A : AnalyticAt ℂ F p := iterate_entire c _ _ (mem_univ _)
  have l : deriv F p ≠ 0 := by
    apply norm_pos_iff.mp
    rw [(state c p m).2.deriv]
    exact (by norm_num : (0:ℝ) < 2).trans d
  have H : ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ g p = p ∧ ∀ᶠ z in 𝓝 p, F (g z) = z := by
    have t := A.analyticAt_localInverse l
    have r := A.hasStrictDerivAt.eventually_right_inverse l
    have v := A.hasStrictDerivAt.eventually_left_inverse l |>.self_of_nhds
    rw [show F p = p from w] at t r v
    exact ⟨_,t,v,r⟩
  obtain ⟨g,t,v,r⟩ := H
  have u := t.continuousAt.tendsto
  rw [v] at u
  have j : Tendsto (fun z ↦ (c,g z,p)) (𝓝 p) (𝓝 (c,p,p)) :=
    tendsto_const_nhds.prodMk_nhds (u.prodMk_nhds tendsto_const_nhds)
  have f := (((continuous_secant m).norm.tendsto _).comp j).eventually_const_lt y
  obtain ⟨R,q,z⟩ := Metric.mem_nhds_iff.mp (t.eventually_analyticAt.and (r.and f))
  refine ⟨R,g,q,fun _ a ↦ (z a).1,v,fun _ a ↦ (z a).2.1,fun x h ↦ ?_⟩
  have I : 2 < ‖secant c (g x) p m‖ := (z h).2.2
  have B := distance_eq c (g x) p m
  rw [show (quad c)^[m] (g x) = x from (z h).2.1,show (quad c)^[m] p = p from w] at B
  nlinarith [dist_nonneg (x:=g x) (y:=p)]

public theorem chart (e : point c p i = p) (a : 1 < ‖mulAt c p i‖) :
    ∃ m R g, Chart c p m R g := by
  obtain ⟨k,b⟩ := pow_unbounded_of_one_lt 2 a
  let m := i*k
  let F := (quad c)^[m]
  have w : F p = p := by unfold F m; rw [iterate_mul]; exact iterate_fixed e _
  have d : 2 < ‖mulAt c p m‖ := by rwa [show m=i*k from rfl,NeutralCycle.weight_pow e,norm_pow]
  exact ⟨m,chart_at w d⟩

namespace Chart
variable (s : Chart c p m R g)
include s

public lemma maps (b : r ≤ R) : MapsTo g (ball p r) (ball p r) := by
  intro z j
  rw [mem_ball]
  linarith [s.shrink _ (ball_subset_ball b j),mem_ball.mp j,dist_nonneg (x:=z) (y:=p)]

public lemma depth (b : r ≤ R) (v : x ∈ ball p r) (n : ℕ) :
    dist (g^[n] x) p ≤ r*(1/2)^n := by
  induction n with
  | zero => simpa using (mem_ball.mp v).le
  | succ n ih =>
    rw [iterate_succ_apply',pow_succ]
    linarith [s.shrink _ (ball_subset_ball b ((s.maps b).iterate n v))]

public lemma equation (b : r ≤ R) (v : x ∈ ball p r) (n : ℕ) :
    (quad c)^[m*n] (g^[n] x) = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,iterate_succ_apply',iterate_add_apply,
      s.right _ (ball_subset_ball b ((s.maps b).iterate n v)),ih]

public lemma preserve {Y : ι → Set ℂ} (b : r ≤ R)
    (q : ∀ i, MapsTo ((quad c)^[m*n]) (Y i) (Y i)) : Preserves Y p r (g^[n]) := by
  refine ⟨?_,fun x a y d e ↦ (s.equation b a n).symm.trans
    ((congrArg ((quad c)^[m*n]) e).trans (s.equation b d n)),
    (s.maps b).iterate n,iterate_fixed s.center _,fun i z j v ↦ ?_⟩
  · intro z j
    clear q
    induction n with
    | zero => exact analyticAt_id
    | succ n ih =>
      rw [iterate_succ']
      exact (s.analytic _ (ball_subset_ball b ((s.maps b).iterate n j))).comp ih
  have l := q i v
  rwa [s.equation b j n] at l

end Chart

end
end MandelbrotArea.Periods.Renorm.Separation

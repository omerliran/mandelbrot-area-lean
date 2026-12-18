module

public import MandelbrotArea.JuliaMarked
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
# Expanding returns and local inverses at marked points

Take a multiple of the eventual period with multiplier bigger
than four. Divided differences then give a uniform two-point
expansion, including for nearby parameters.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip
variable {p a₀ c' : ℂ} {m : ℕ} {L : ℝ} {G H : ℂ → ℂ}

public structure Data (c z p : ℂ) (i n : ℕ) : Prop where
  marked : Marked c z
  arrive : point c z i = p
  returns : point c p n = p
  pos : 0 < n
  gain : 4 < ‖mulAt c p n‖

public lemma Marked.data (u : Marked c z)
    (h : Recurrence.Nonrecurrent c) :
    ∃ (p : ℂ) (i n : ℕ), Data c z p i n := by
  obtain ⟨p,_,m,a,g,i,t⟩ := u.1
  have r : 1 < ‖mulAt c p m‖ := h.repels a g
  obtain ⟨k,d⟩ := pow_unbounded_of_one_lt 4 r
  have b : 0 < k := Nat.pos_of_ne_zero fun f ↦ by rw [f,pow_zero] at d; norm_num at d
  refine ⟨p,i,m*k,u,t,(IsPeriodicPt.mul_const (show IsPeriodicPt (quad c) m p from g) k).eq,
    Nat.mul_pos a b,?_⟩
  rwa [NeutralCycle.weight_pow g,norm_pow]

public lemma Data.expands (d : Data c z p i n) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ a in 𝓝 c, ∀ x ∈ ball p R, ∀ y ∈ ball p R,
      4 * dist x y ≤ dist (point a x n) (point a y n) := by
  have u : 4 < ‖secant c p p n‖ := by rw [secant_diag]; exact d.gain
  have t := ((continuous_secant n).norm.tendsto (c,p,p)).eventually_const_lt u
  obtain ⟨R,b,q⟩ := Metric.mem_nhds_iff.mp t
  refine ⟨R,b,?_⟩
  filter_upwards [ball_mem_nhds _ b] with a h x hx y hy
  rw [point,point,distance_eq]
  exact mul_le_mul_of_nonneg_right (le_of_lt (q (show (a,x,y) ∈ ball (c,p,p) R by
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq]
    exact max_lt h (max_lt hx hy)))) dist_nonneg

public structure Inverse (c z p : ℂ) (i : ℕ) (G : ℂ → ℂ) : Prop where
  center : G p = z
  right : ∀ᶠ w in 𝓝 p, point c (G w) i = w
  left : ∀ᶠ w in 𝓝 z, G (point c w i) = w
  cont : ∀ᶠ w in 𝓝 p, ContinuousAt G w

public lemma inverse_exists (a : point c z i = p) (s : mulAt c z i ≠ 0) :
    ∃ G, Inverse c z p i G := by
  subst p
  have D : Differentiable ℂ ((quad c)^[i]) := fun w ↦ (state _ _ _).2.differentiableAt
  have A : AnalyticAt ℂ ((quad c)^[i]) z := D.analyticAt z
  have b : deriv ((quad c)^[i]) z ≠ 0 := by rw [(state _ _ _).2.deriv]; exact s
  have T := A.analyticAt_localInverse b
  have l := A.hasStrictDerivAt.eventually_left_inverse b
  exact ⟨_,l.self_of_nhds,A.hasStrictDerivAt.eventually_right_inverse b,l,
    T.eventually_analyticAt.mono fun _ m ↦ m.continuousAt⟩

public lemma Data.charts (d : Data c z p i n) :
    ∃ G H, Inverse c p p n G ∧ Inverse c z p i H := by
  obtain ⟨G,g⟩ := inverse_exists d.returns (norm_pos_iff.mp (by linarith [d.gain]))
  obtain ⟨H,t⟩ := inverse_exists d.arrive (norm_pos_iff.mp (positive d.marked.1.safe i))
  exact ⟨G,H,g,t⟩

public lemma Inverse.back (a : Inverse c z p i G) (h : c ∈ M) :
    ∀ᶠ w in 𝓝 p, ContinuousAt G w ∧ (w ∈ body c → G w ∈ body c) ∧
      (w ≠ p → G w ≠ z) := by
  filter_upwards [a.cont,a.right] with w m b
  refine ⟨m,fun t ↦ (body_iff h).mpr ?_,fun v l ↦ v ?_⟩
  · have F := (body_iff h).mp t
    rw [← b,value_iter] at F
    exact le_antisymm (value_le c (G w)) (le_of_not_gt fun q ↦
      (pow_lt_one₀ (value_pos _ _).le q (by positivity : (2:ℕ)^i ≠ 0)).ne F)
  · rw [← b,l,← a.center,a.right.self_of_nhds]

public lemma Inverse.basin (a : Inverse c p p n G)
    (v : 0 < L) (d : ∀ x ∈ ball p L, ∀ y ∈ ball p L,
      4 * dist x y ≤ dist (point c x n) (point c y n)) :
    ∀ᶠ w in 𝓝 p, dist (G w) p ≤ dist w p := by
  have t := a.cont.self_of_nhds.tendsto
  rw [a.center] at t
  filter_upwards [t (ball_mem_nhds p v),a.right] with w m r
  have u := d _ m p (mem_ball_self v)
  have b := a.right.self_of_nhds
  rw [a.center] at b
  rw [r,b] at u
  linarith [dist_nonneg (x:=G w) (y:=p)]

end
end MandelbrotArea.Periods.Renorm.Julia

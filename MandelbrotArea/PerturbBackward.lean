module

public import MandelbrotArea.PerturbMargin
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
# Extending inverse branches along a cycle missing the marked critical orbit
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

@[expose] public def Reaches (F : ℂ × ℂ → ℂ) (k : ℕ) (a x : ℂ) (r : ℝ) :=
  ∃ n, (∀ i ≤ n, ‖track F a i‖ ≤ 5) ∧ track F a n ∈ ball x r ∧
    (track F a n = x → mult F k a x = 0)

public structure Inverse (F : ℂ × ℂ → ℂ) (a x : ℂ) (r : ℝ)
    (n : ℕ) (y : ℂ) (f : ℂ → ℂ) : Prop where
  ana : AnalyticOnNhd ℂ f (ball x r)
  base : f x = y
  image : ∀ z ∈ ball x r, (act F a)^[n] (f z) = z
  bound : ∀ z ∈ ball x r, ∀ i ≤ n, ‖(act F a)^[i] (f z)‖ ≤ 5

namespace Inside
variable (h : Inside F k a x)
include h

public lemma backward (o : 0 < r) (v : r ≤ 1) (l : ¬Reaches F k a x r)
    (n : ℕ) (y : ℂ) (b : Inside F k a y) (e : (act F a)^[n] y = x) :
    ∃ f, Inverse F a x r n y f := by
  induction n generalizing y with
  | zero =>
    refine ⟨id,⟨analyticOnNhd_id,e.symm,fun _ _ ↦ rfl,?_⟩⟩
    intro z hz i hi
    rw [Nat.eq_zero_of_le_zero hi,iterate_zero_apply,id_eq]
    rw [mem_ball,dist_eq_norm] at hz
    linarith only [hz,h.toConfined.tight,v,norm_sub_norm_le z x]
  | succ n ih =>
    rw [iterate_succ_apply] at e
    obtain ⟨g,u⟩ := ih (act F a y) (b.rotate 1) e
    have avoid (z) (hz : z ∈ ball x r) : g z ≠ value F a := by
      intro t
      apply l
      have m (i : ℕ) : track F a (i+1) = (act F a)^[i] (g z) := by
        rw [track,iterate_succ_apply,t];rfl
      have q : track F a (n+1) = z := (m _).trans (u.image z hz)
      refine ⟨n+1,?_,q.symm ▸ hz,?_⟩
      · intro i hi
        cases i with
        | zero => exact (show ‖(0:ℂ)‖ ≤ 5 by norm_num)
        | succ i => rw [m];exact u.bound z hz i (by omega)
      intro w
      have eq := q.symm.trans w
      rw [eq,u.base] at t
      have t' := (h.small.unique_value h.small_param b.start).mp t
      have d : x = (act F a)^[n+1] y := by rw [iterate_succ_apply,e]
      rw [d,b.weight]
      exact b.critical t'
    obtain ⟨f,d,t,j⟩ := h.small.inverse (f:=fun _ ↦ a) o u.ana analyticOnNhd_const
      (fun _ _ ↦ h.small_param) (fun z hz ↦
        (show ‖g z‖ ≤ 5 from u.bound z hz 0 (Nat.zero_le _)).trans (by norm_num))
      avoid b.start u.base.symm
    refine ⟨f,⟨d,t,fun z hz ↦ ?_,?_⟩⟩
    · rw [iterate_succ_apply,(j _ hz).2,u.image _ hz]
    intro z hz i hi
    cases i with
    | zero => exact (j _ hz).1
    | succ i =>
      rw [iterate_succ_apply,(j _ hz).2]
      exact u.bound _ hz _ (by omega)

public theorem approach (o : 0 < r) (v : r ≤ 1) : Reaches F k a x r := by
  by_contra d
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h.attracting).mul_const
    (10/r)
  rw [zero_mul] at t
  obtain ⟨n,hn⟩ := (t.eventually_lt_const zero_lt_one).exists
  have m : (act F a)^[k*n] x = x := by rw [iterate_mul,iterate_fixed h.fixed]
  obtain ⟨g,w⟩ := h.backward o v d _ x h m
  have b : MapsTo g (ball x r) (closedBall (g x) 10) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm,w.base]
    exact (norm_sub_le _ _).trans (by
      have y : ‖g z‖ ≤ 5 := w.bound z hz 0 (Nat.zero_le _)
      linarith only [y,h.start])
  have p := Complex.norm_deriv_le_div_of_mapsTo_ball w.ana.differentiableOn b o
  have q : HasDerivAt ((act F a)^[k]) (mult F k a x) x :=
    (h.slice k).differentiableAt.hasDerivAt
  have j := q.iterate x h.fixed n
  rw [← iterate_mul] at j
  have i := j.comp_of_eq x (w.ana x (mem_ball_self o)).differentiableAt.hasDerivAt w.base.symm
  have a' : (act F a)^[k*n] ∘ g =ᶠ[𝓝 x] id :=
    mem_of_superset (ball_mem_nhds _ o) w.image
  have s := congrArg norm ((i.congr_of_eventuallyEq a'.symm).unique (hasDerivAt_id _))
  rw [norm_mul,norm_pow,norm_one] at s
  exact hn.not_ge (s ▸ mul_le_mul_of_nonneg_left p (pow_nonneg (norm_nonneg _) n))

end Inside

end
end MandelbrotArea.Periods.Perturbation

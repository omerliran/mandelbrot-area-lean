module

public import MandelbrotArea.AffineLandau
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
# Rescaling the Wronskian estimate to a parameter disk
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Cartan
noncomputable section


variable {z w : ℂ} {r R d t B x M P : ℝ} {f g h F G H : ℂ → ℂ}

variable {a b : ℂ}

@[expose] public def zoom (a b : ℂ) (z : ℂ) := a+b*z

public lemma zoom_zero (a b : ℂ) : zoom a b 0 = a := by simp [zoom]

public lemma zoom_first (u : AnalyticAt ℂ F (zoom a b z)) :
    deriv (F ∘ zoom a b) z = deriv F (zoom a b z) * b := by
  have t : HasDerivAt (zoom a b) b z := by
    have v := ((hasDerivAt_id' z).const_mul b).const_add a
    rw [mul_one] at v
    exact v
  exact (u.differentiableAt.hasDerivAt.comp z t).deriv

public lemma zoom_second (p : 0 < R) (u : AnalyticOnNhd ℂ F (ball a R)) (b : ℂ) :
    deriv (deriv (F ∘ zoom a b)) 0 = deriv (deriv F) a * b^2 := by
  have v : Continuous (zoom a b) := continuous_const.add (continuous_const.mul continuous_id)
  have k : ∀ᶠ z in 𝓝 (0:ℂ), zoom a b z ∈ ball a R :=
    v.continuousAt.eventually (isOpen_ball.eventually_mem (by rw [zoom_zero]; exact mem_ball_self p))
  have t : deriv (F ∘ zoom a b) =ᶠ[𝓝 0] (fun z ↦ (deriv F ∘ zoom a b) z * b) :=
    k.mono (fun _ m ↦ zoom_first (u _ m))
  have l := u _ (show zoom a b 0 ∈ ball a R by rw [zoom_zero]; exact mem_ball_self p)
  have q : AnalyticAt ℂ (deriv F ∘ zoom a b) 0 :=
    l.deriv.comp (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  rw [t.deriv_eq,(q.differentiableAt.hasDerivAt.mul_const b).deriv,zoom_first l.deriv,zoom_zero]
  ring

public lemma Relation.comp (s : Relation F G H a R) (p : 0 < R) (b : ℂ) (w : ‖b‖ = R/2) :
    Relation (F ∘ zoom a b) (G ∘ zoom a b) (H ∘ zoom a b) 0 2 := by
  have d : MapsTo (zoom a b) (ball 0 2) (ball a R) := by
    intro z v
    rw [zoom,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,w]
    linarith only [mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp v) p]
  have t (z) : AnalyticAt ℂ (zoom a b) z :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  exact ⟨fun z v ↦ (s.left _ (d v)).comp (t z),fun z v ↦ (s.right _ (d v)).comp (t z),
    fun z v ↦ (s.top _ (d v)).comp (t z),by simp only [comp_apply,zoom_zero]; exact s.zero,
    fun _ v ↦ s.nz _ (d v),fun _ v ↦ s.rel _ (d v)⟩

public theorem Relation.scale (s : Relation F G H a R) (p : 0 < R) :
    ‖wr F G a‖ * (R/2)^3 ≤ limitCost 1200 := by
  let b : ℂ := ((R/2:ℝ):ℂ)
  have v : ‖b‖ = R/2 := (Complex.norm_real _).trans (Real.norm_of_nonneg (half_pos p).le)
  have q : zoom a b 0 ∈ ball a R := by rw [zoom_zero]; exact mem_ball_self p
  have y := landau (s.comp p b v)
  have t : wr (F ∘ zoom a b) (G ∘ zoom a b) 0 = wr F G a * b^3 := by
    rw [wr,wr,zoom_first (s.left _ q),zoom_first (s.right _ q),zoom_second p s.left,
      zoom_second p s.right,zoom_zero]
    ring
  rwa [t,norm_mul,norm_pow,v] at y

end
end MandelbrotArea.Cartan

module

public import MandelbrotArea.RayLanding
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Projection from the plane onto a postcritically finite filled set

Send an escaping point to the landing point of its ray.
Uniform convergence supplies continuity across the filled set.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip

open Classical in
@[expose] public def retract (c z : ℂ) : ℂ :=
  if z ∈ body c then z else land c (coord c z / (value c z : ℂ))

public lemma angle_norm (c z : ℂ) : ‖coord c z / (value c z : ℂ)‖ = 1 := by
  rw [norm_div,coord_norm,Complex.norm_real,Real.norm_of_nonneg (value_pos _ _).le,
    div_self (value_pos _ _).ne']

public lemma retract_self (m : z ∈ body c) : retract c z = z := by
  rw [retract,ite_eq_left m]

public lemma retract_out (m : z ∉ body c) :
    retract c z = land c (coord c z / (value c z : ℂ)) := by
  rw [retract,ite_eq_right m]

public lemma trace (h : c ∈ M) (m : x ∉ body c) :
    path c (coord c x / (value c x : ℂ)) (-Real.log (value c x)) = x := by
  rw [path,neg_neg,Real.exp_log (value_pos _ _),
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (value_pos _ _).ne'),invert h m]

section
variable (h : Shrinking c)
include h

public theorem Shrinking.retract_mem (z : ℂ) : retract c z ∈ body c := by
  by_cases m : z ∈ body c
  · rwa [retract_self m]
  rw [retract_out m]
  exact Shrinking.land_mem h (angle_norm c z)

public lemma Shrinking.retract_approx (p : 0 < ε) :
    ∃ b : ℝ, b < 1 ∧ ∀ z : ℂ, b < value c z → dist (retract c z) z < ε := by
  obtain ⟨a,v,l⟩ := Shrinking.near_land h p
  refine ⟨Real.exp (-a),Real.exp_lt_one_iff.mpr (by linarith),fun z t ↦ ?_⟩
  by_cases m : z ∈ body c
  · rwa [retract_self m,dist_self]
  have P := value_pos c z
  have k := lt_of_le_of_ne (value_le c z) (mt (body_iff h.mem).mpr m)
  have d := Real.log_le_log (Real.exp_pos _) t.le
  rw [Real.log_exp] at d
  have u := l _ (angle_norm c z) _ (neg_pos.mpr (Real.log_neg P k)) (by linarith)
  rwa [trace h.mem m,← retract_out m] at u

public theorem Shrinking.retract_cont : Continuous (retract c) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases m : z ∈ body c
  · rw [ContinuousAt,retract_self m]
    apply Metric.tendsto_nhds.mpr
    intro ε p
    obtain ⟨b,v,L⟩ := Shrinking.retract_approx h (half_pos p)
    rw [← (body_iff h.mem).mp m] at v
    filter_upwards [((value_cont c).tendsto z).eventually_const_lt v,
      ball_mem_nhds z (half_pos p)] with x q y
    exact (dist_triangle _ x _).trans_lt (by linarith [L x q,mem_ball.mp y])
  · have t := (coord_cont h.mem m).div
      (Complex.continuous_ofReal.comp (value_cont c)).continuousAt
      (Complex.ofReal_ne_zero.mpr (value_pos _ _).ne')
    have k : Tendsto (fun x ↦ coord c x / (value c x : ℂ))
        (𝓝 z) (𝓝[sphere 0 1] (coord c z / (value c z : ℂ))) :=
      tendsto_nhdsWithin_iff.mpr ⟨t,Eventually.of_forall fun x ↦ by
        rw [mem_sphere,dist_zero_right,angle_norm]⟩
    have d : ContinuousAt (fun x ↦ land c (coord c x / (value c x : ℂ))) z :=
      ((Shrinking.continuous_land h) _ (by rw [mem_sphere,dist_zero_right,angle_norm])).tendsto.comp k
    apply d.congr_of_eventuallyEq
    filter_upwards [(body_compact h.mem).isClosed.isOpen_compl.mem_nhds m]
      with x hx using retract_out hx

public theorem Shrinking.retract_range : range (retract c) = body c :=
  Set.Subset.antisymm (range_subset_iff.mpr (Shrinking.retract_mem h))
    fun x m ↦ ⟨x,retract_self m⟩

public theorem Shrinking.connected_body : IsPathConnected (body c) := by
  rw [← Shrinking.retract_range h]
  exact isPathConnected_range (Shrinking.retract_cont h)

end

variable (h : ReturnJet.finiteCritical c) (e : c ∉ centers)
include h e

public theorem retract_mem (z : ℂ) : retract c z ∈ body c :=
  Shrinking.retract_mem (finite_shrinking h e) z

public lemma retract_approx (p : 0 < ε) :
    ∃ b : ℝ, b < 1 ∧ ∀ z : ℂ, b < value c z → dist (retract c z) z < ε :=
  Shrinking.retract_approx (finite_shrinking h e) p

public theorem retract_cont : Continuous (retract c) :=
  Shrinking.retract_cont (finite_shrinking h e)

public theorem retract_range : range (retract c) = body c :=
  Shrinking.retract_range (finite_shrinking h e)

public theorem connected_body : IsPathConnected (body c) :=
  Shrinking.connected_body (finite_shrinking h e)

end
end MandelbrotArea.Periods.Renorm.Julia

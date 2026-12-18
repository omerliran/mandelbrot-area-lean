module

public import MandelbrotArea.DerivativeCoverage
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
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Connecting any two points of an open connected plane domain by an entire parametrization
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

namespace Sublevel
variable {U V : Set ℂ} {a b u : ℂ} {D K ε η : ℝ} {F G : ℂ → ℂ}

@[expose] public def pathEnds (U : Set ℂ) (a : ℂ) : Set ℂ :=
  {b | ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧ g 0 = a ∧ g 1 = b ∧
    ∀ t ∈ Icc (0:ℝ) 1, g t ∈ U}

public lemma path_space (o : IsOpen U) (c : Continuous g)
    (b : ∀ t ∈ Icc (0:ℝ) 1, g t ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0:ℝ) 1, ball (g t) ε ⊆ U := by
  let f := fun x : ℝ ↦ g x
  have d : Continuous f := c.comp Complex.continuous_ofReal
  obtain ⟨ε,p,m⟩ := (isCompact_Icc.image d).exists_thickening_subset_open o
    (show f '' Icc (0:ℝ) 1 ⊆ U by rintro _ ⟨z,w,rfl⟩; exact b z w)
  exact ⟨ε,p,fun t w _ u ↦ m (mem_thickening_iff.mpr ⟨g t,⟨t,w,rfl⟩,mem_ball.mp u⟩)⟩

public lemma path_extend (o : IsOpen U) (e : ball b (2*R) ⊆ U)
    (v : x ∈ pathEnds U a) (t : dist x b < R) : b ∈ pathEnds U a := by
  obtain ⟨g,h,u,rfl,w⟩ := v
  have c : Continuous g := continuous_iff_continuousAt.mpr fun z ↦ (h z).continuousAt
  obtain ⟨ε,q,k⟩ := path_space o c w
  have f : ∀ᶠ z : ℝ in 𝓝 1, g z ∈ ball b R := by
    have s : g ((1:ℝ):ℂ) ∈ ball b R := by rw [Complex.ofReal_one]; exact mem_ball.mpr t
    exact (c.comp Complex.continuous_ofReal).continuousAt.eventually (isOpen_ball.eventually_mem s)
  obtain ⟨d,j,l⟩ := Metric.eventually_nhds_iff.mp f
  let A := max 0 (1-d/2)
  have m : A < 1 := max_lt zero_lt_one (by linarith only [j])
  have y : 0 ≤ A := le_max_left _ _
  have z := (tendsto_pow_atTop_nhds_zero_of_lt_one y m).mul_const ‖b-g 1‖
  rw [zero_mul] at z
  obtain ⟨N,i,B⟩ := ((eventually_gt_atTop 0).and (z.eventually_lt_const q)).exists
  refine ⟨fun a ↦ g a + a^N*(b-g 1),fun _ ↦ (h _).add ((analyticAt_id.pow _).mul
    analyticAt_const),by simp [i.ne',u],by simp,?_⟩
  intro r a
  have D : dist (g (r:ℂ)+(r:ℂ)^N*(b-g 1)) (g r) = r^N*‖b-g 1‖ := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg a.1]
  rcases le_total r A with r₀|r₀
  · apply k r a
    rw [mem_ball,D]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.1 r₀ N)
      (norm_nonneg _)) B
  have v : dist (g (r:ℂ)) b < R := mem_ball.mp (l (y:=r) (by
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith only [a.2,j,r₀,show 1-d/2 ≤ A from
      le_max_right _ _]))
  apply e
  rw [mem_ball]
  have C : r^N*‖b-g 1‖ ≤ ‖b-g 1‖ := mul_le_of_le_one_left
    (norm_nonneg _) (pow_le_one₀ a.1 a.2)
  rw [← dist_eq_norm,dist_comm] at C
  rw [← dist_eq_norm,dist_comm b] at D
  exact (dist_triangle _ (g (r:ℂ)) b).trans_lt (by linarith only [D,C,v,t])

public theorem entire_path (o : IsOpen U) (p : IsPreconnected U) (h : a ∈ U) (t : b ∈ U) :
    b ∈ pathEnds U a := by
  have r : a ∈ pathEnds U a :=
    ⟨fun _ ↦ a,fun _ ↦ analyticAt_const,rfl,rfl,fun _ _ ↦ h⟩
  have s : IsOpen (pathEnds U a) := by
    apply Metric.isOpen_iff.mpr
    intro x v
    have g : x ∈ U := by
      obtain ⟨f,_,_,rfl,y⟩ := v
      simpa only [Complex.ofReal_one] using y 1 (right_mem_Icc.mpr zero_le_one)
    obtain ⟨R,k,w⟩ := Metric.isOpen_iff.mp o x g
    refine ⟨R/4,by positivity,?_⟩
    intro y hy
    exact path_extend (R:=R/4) o ((ball_subset_ball'
      (by linarith only [mem_ball.mp hy,k])).trans w) v (by rwa [dist_comm])
  refine p.subset_of_closure_inter_subset s ⟨a,h,r⟩ ?_ t
  rintro y ⟨v,w⟩
  obtain ⟨R,k,e⟩ := Metric.isOpen_iff.mp o y w
  obtain ⟨x,u,d⟩ := Metric.mem_closure_iff.mp v (R/2) (half_pos k)
  exact path_extend (R:=R/2) o ((ball_subset_ball (by linarith)).trans e) u
    (by rwa [dist_comm])

end Sublevel

end
end MandelbrotArea.Periods.Renorm.Visits

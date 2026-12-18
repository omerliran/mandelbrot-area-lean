module

public import MandelbrotArea.RimReturnGapDescent
public import MandelbrotArea.RescaleRise
public import MandelbrotArea.CubicCenter
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.MetricSpace.Contracting

/-!
# A quantitative obstruction to shrinking a disk around a fixed point
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Rate
variable {θ : ℝ} {g : ℂ → ℂ}

/-- A lower bound per iterate for every periodic multiplier up through time n. -/
public structure Safe (c : ℂ) (n : ℕ) (θ : ℝ) : Prop where
  pos : 0 < θ
  one : θ ≤ 1
  fixed : ∀ q ≤ n, ∀ x, (quad c)^[q] x = x → θ^q ≤ ‖mulAt c x q‖

public lemma Safe.weaken (s : Safe c n θ) (u : i ≤ n) : Safe c i θ :=
  ⟨s.pos,s.one,fun q h ↦ s.fixed q (h.trans u)⟩

public lemma safe_one (s : NoShort c n) : Safe c n 1 := by
  refine ⟨one_pos,le_rfl,?_⟩
  intro q h x e
  rw [one_pow]
  by_contra! t
  exact s _ h ⟨x,(state _ _ _).1.trans e,t⟩

public lemma pick (u : 0 < r) (l : r < R) (e : Differentiable ℂ g)
    (m : MapsTo g (ball z R) (closedBall z r)) (h : x ∈ ball z R) (a : g x = x) :
    ‖deriv g x‖ ≤ r/R := by
  let G : ℂ → ℂ := fun y ↦ g (y+z) - z
  have d : Differentiable ℂ G :=
    (e.comp (differentiable_id.add_const z)).sub_const z
  have f : MapsTo G (ball 0 R) (closedBall 0 r) := by
    intro y hy
    have k : y+z ∈ ball z R := by
      simpa only [mem_ball,dist_eq_norm,add_sub_cancel_right] using mem_ball_zero_iff.mp hy
    rw [mem_closedBall_zero_iff]
    simpa only [dist_eq_norm] using mem_closedBall.mp (m k)
  have v : ‖x-z‖ < R := by simpa only [mem_ball,dist_eq_norm] using h
  have j : HasDerivAt G (deriv g x) (x-z) := by
    have b := ((e x).hasDerivAt.comp_of_eq (x-z)
      ((hasDerivAt_id' (𝕜:=ℂ) (x-z)).add_const z) (sub_add_cancel x z).symm).sub_const z
    rw [mul_one] at b
    exact b
  have t := Complex.norm_deriv_le_mul_div_of_mapsTo_ball d.contDiff.contDiffOn f v
  rw [j.deriv,show G (x-z) = x-z by simp [G,a]] at t
  have p := u.trans l
  have w : 0 < R^2-‖x-z‖^2 :=
    sub_pos.mpr (pow_lt_pow_left₀ v (norm_nonneg _) (by decide))
  refine t.trans ?_
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ u.le l.le 2))
    (sq_nonneg ‖x-z‖)]

public lemma Safe.disk (s : Safe c n θ) (t : q ≤ n) (u : 0 < r)
    (m : MapsTo ((quad c)^[q]) (ball z R) (closedBall z r)) : θ^q * R ≤ r := by
  by_cases l : r < R
  case neg =>
    rw [not_lt] at l
    exact (mul_le_mul_of_nonneg_left l (pow_nonneg s.pos.le _)).trans
      (mul_le_of_le_one_left u.le (pow_le_one₀ s.pos.le s.one))
  let F := (quad c)^[q]
  have e : Differentiable ℂ F := fun x ↦ (state c x q).2.differentiableAt
  have d : closedBall z r ⊆ ball z R := closedBall_subset_ball l
  have b : StrictImage (ball z R) (closedBall z r) F (R+‖z‖) := by
    refine ⟨by linarith [norm_nonneg z],?_,isOpen_ball,isCompact_closedBall _ _,d,
      e.differentiableOn,m⟩
    intro x h
    rw [mem_ball_zero_iff]
    have t := mem_ball.mp h
    rw [dist_eq_norm] at t
    linarith [norm_sub_norm_le x z]
  obtain ⟨j,h⟩ := b.contracts (by norm_num : 0 < (1:ℝ)/2)
  have f : MapsTo F (closedBall z r) (closedBall z r) := m.mono_left d
  have y := f.iterate j
  have g : ∀ x ∈ closedBall z r, ∀ w ∈ closedBall z r,
      dist (F^[j] x) (F^[j] w) ≤ 1/2 * dist x w := by
    intro x hx w hw
    rw [dist_eq_norm,dist_eq_norm]
    exact (convex_closedBall z r).norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ e.iterate j y) (fun y t ↦ (h y t).le) hw hx
  let K : NNReal := ⟨1/2,by norm_num⟩
  have k : ContractingWith K (y.restrict _ _ _) :=
    ⟨show (1:ℝ)/2 < 1 by norm_num,LipschitzWith.of_dist_le_mul fun x w ↦ g _ x.2 _ w.2⟩
  obtain ⟨x,hx,p,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    y k (mem_closedBall_self u.le) (edist_ne_top _ _)
  have a : F x = x := by
    have t := g _ (f hx) _ hx
    change F^[j] x = x at p
    rw [← iterate_succ_apply,iterate_succ_apply',p] at t
    exact dist_le_zero.mp (by linarith)
  have w := pick u l e m (d hx) a
  change ‖deriv ((quad c)^[q]) x‖ ≤ r/R at w
  rw [(state c x q).2.deriv] at w
  exact (le_div_iff₀ (u.trans l)).mp ((s.fixed q t x a).trans w)

end Rate

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic

module

public import MandelbrotArea.LocalComparison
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Every small target has a controlled first encounter

Subdivide each univalent chart by the same finite cover as in the
single-passage argument. The small-scale comparison along the
overlapping disks prevents a chart containing the critical value
from extending beyond distance R².
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

namespace Gate
variable (s : Gate c τ δ R U)
include s

public theorem entrance (h : Paths c R U n) (a : Guard U y r) (p : Pullback c y n r g)
    (b : c ∈ g '' disk) : g '' disk ⊆ ball c (R^2) := by
  obtain ⟨I,d,l⟩ := s.count
  let A (i : ↥I) := disk ∩ ball i.val.val (1/8192)
  let F (i : ↥I) := g '' A i
  have k := (convex_ball (0:ℂ) (1:ℝ)).isPreconnected.image g p.ana.continuousOn
  have m : ∀ w ∈ g '' disk, ∃ i, w ∈ F i := by
    rintro _ ⟨w,t,rfl⟩
    obtain ⟨i,v⟩ := d w t
    exact ⟨i,w,⟨t,mem_ball.mpr v⟩,rfl⟩
  have o : Continuous (drift c τ R) :=
    (continuous_id.dist continuous_const).add continuous_const
  have g₀ (i) : ∀ x ∈ F i, ∀ z ∈ F i, drift c τ R x ≤ 9*drift c τ R z := by
    have j := a.shrink (mem_closedBall_zero_iff.mp i.val.property)
    have q : MapsTo ((quad c)^[n]) (F i) (ball (y+(r:ℂ)*i.val.val) (r/2/4096)) := by
      rintro _ ⟨w,⟨l,v⟩,rfl⟩
      rw [p.solves _ l]
      exact Recurrence.scale a.1 (mem_ball.mp v)
    have w : IsPreconnected (A i) := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have z : IsPreconnected (F i) := w.image _ (p.ana.continuousOn.mono inter_subset_left)
    have t := h _ _ j _ z (q.mono_right (ball_subset_ball (by linarith [a.1])))
    exact fun _ v _ m ↦ s.compare j t z q v m
  have r₀ := mul_pos s.control.tau (sq_pos_of_pos s.pos)
  have e : 0 < drift c τ R c := by simpa [drift] using r₀
  intro x v
  have r := count_ratio o F k m g₀ e v b
  rw [Fintype.card_coe,drift,drift,dist_self] at r
  exact mem_ball.mpr (by linarith [mul_le_mul_of_nonneg_right l (sq_nonneg R)])

public theorem paths (n : ℕ) : Paths c R U n := by
  induction n with
  | zero => exact fun _ _ a _ _ t ↦ .inl (lift_zero a.1 t)
  | succ n ih =>
    intro y r a S h t
    have m : MapsTo ((quad c)^[n]) (quad c '' S) (ball y r) := by
      rintro _ ⟨x,b,rfl⟩
      exact t b
    rcases ih y r a (quad c '' S) (h.image (quad c) (entire c 1).continuous.continuousOn) m with
      ⟨g,p,k⟩|⟨j,i,e,w,v⟩
    · by_cases d : c ∈ g '' disk
      · refine .inr ⟨0,n,rfl,fun z b ↦ ?_,g,p,k⟩
        have q := (s.entrance ih a p d) (k (mem_image_of_mem _ b))
        rw [mem_ball,dist_eq_norm,quad,add_sub_cancel_right,norm_pow,
          sq_lt_sq₀ (norm_nonneg _) s.pos.le] at q
        exact mem_ball_zero_iff.mpr q
      exact .inl (lift_step p d h (fun _ j ↦ k (mem_image_of_mem _ j)))
    refine .inr ⟨j+1,i,by omega,?_,?_⟩
    · intro z b
      rw [iterate_succ_apply]
      exact w (mem_image_of_mem _ b)
    rwa [iterate_succ,image_comp]

end Gate

end
end MandelbrotArea.Periods.Renorm.Contraction

module

public import MandelbrotArea.CriticalEntrance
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
# Shrinking at the Julia boundary

Split a pullback at its first critical encounter. A long segment
on the critical side is small by critical shrinking. In the other
case a long univalent segment is small by expansion at an escaping
point, with only a bounded number of quadratic steps left.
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

public lemma guard (m : y ∈ body c) : ∃ r, Guard U y r := by
  obtain ⟨r,p,u⟩ := Metric.isOpen_iff.mp s.space _ (s.around m)
  exact ⟨r/2,half_pos p,by rwa [mul_div_cancel₀ r (by norm_num : (2:ℝ) ≠ 0)]⟩

public theorem shrink_at (d : y ∈ frontier (body c)) : ∃ r, 0 < r ∧ Shrinks c y r := by
  have h := s.control.returns.exceptional_mem.1
  obtain ⟨r,a⟩ := s.guard ((body_compact h).isClosed.frontier_subset d)
  have l : 0 < r/4096 := by have := a.1; positivity
  obtain ⟨w,p,v⟩ := escape_near d l
  have C (ε : ℝ) (u : 0 < ε) :
      ∀ᶠ n : ℕ in atTop, ∀ S, IsPreconnected S →
        MapsTo ((quad c)^[n]) S (ball y (r/4096)) → Lift c y n r S → Narrow S ε := by
    filter_upwards [(Recurrence.region h).large h v (2*r/ε)
      (by have := a.1; positivity)] with n g S k t b x m z j
    obtain ⟨f,i,s⟩ := b
    exact (plain i).diameter p k t ⟨x,m,s m⟩ u g m j
  refine ⟨_,l,fun ε u ↦ ?_⟩
  obtain ⟨N,b⟩ := eventually_atTop.mp (s.control.shrink s.pos s.le ε u)
  obtain ⟨σ,g,e⟩ := finite c N u
  obtain ⟨B,k⟩ := eventually_atTop.mp (C _ g)
  filter_upwards [C _ u,eventually_ge_atTop (B+N)] with n f m S j t
  rcases s.paths n _ _ a _ j
      (t.mono_right (ball_subset_ball (by linarith [a.1]))) with z|⟨i,o,v,q,D⟩
  · exact f S j t z
  rcases le_or_gt N i with l|l
  · exact b _ l S j q
  apply e (i+1) l S j
  apply k o (by omega) _ (j.image _ (entire c _).continuous.continuousOn) _ D
  rintro _ ⟨x,y,rfl⟩
  rw [← iterate_add_apply,← v]
  exact t y

public theorem empty : interior (body c) = ∅ := by
  refine eq_empty_of_forall_notMem fun x m ↦ ?_
  obtain ⟨B,b⟩ := interior_bound m
  have h := s.control.returns
  obtain ⟨y,_,F,t,l⟩ := (body_compact h.exceptional_mem.1).tendsto_subseq
    (x:=point c x) (forward (interior_subset m))
  obtain ⟨r,p,g⟩ := s.shrink_at (limit_boundary h t.tendsto_atTop b l)
  obtain ⟨a,u,k⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp m)
  let f := fun n (w : ℂ) ↦ point c w n
  have j (n) : DifferentiableOn ℂ (f n) (ball x a) := (entire c n).differentiableOn
  have q (n) : MapsTo (f n) (ball x a) (closedBall (f n x) 4) := by
    intro z t
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans
      ((add_le_add (k t n) (interior_subset m n)).trans (by norm_num))
  obtain ⟨δ,d,e⟩ := exists_between (show 0 < min a (a*r/8) by positivity)
  let w := x+((δ/2:ℝ):ℂ)
  have i : dist w x = δ/2 := by
    unfold w
    rw [dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg (half_pos d).le]
  obtain ⟨o,D,v⟩ := ((t.tendsto_atTop.eventually (g _ (half_pos d))).and
    (Metric.tendsto_nhds.mp l (r/2) (half_pos p))).exists
  have z := lt_min_iff.mp e
  have A : MapsTo ((quad c)^[F o]) (ball x δ) (ball y r) := by
    intro a' k
    have W := mem_ball.mp k
    have H := Complex.dist_le_div_mul_dist_of_mapsTo_ball (j (F o)) (q (F o))
      (mem_ball.mpr (W.trans z.1))
    rw [div_mul_eq_mul_div] at H
    have E : 4*dist a' x/a < r/2 := (div_lt_iff₀ u).mpr (show 4*dist a' x < r/2*a by nlinarith [z.2])
    apply mem_ball.mpr
    apply (dist_triangle _ (f (F o) x) _).trans_lt
    change dist (f (F o) a') _ + dist (f (F o) x) y < r
    change dist (f (F o) x) y < r/2 at v
    linarith
  have T := D _ (convex_ball _ _).isPreconnected A x (mem_ball_self d) w
    (mem_ball.mpr (by linarith [dist_comm w x]))
  linarith [dist_comm w x]

end Gate

end
end MandelbrotArea.Periods.Renorm.Contraction

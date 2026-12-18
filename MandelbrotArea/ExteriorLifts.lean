module

public import MandelbrotArea.ExteriorChains
public import MandelbrotArea.ChebyshevStrip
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
# Chains with uniform control under all pullbacks

In an exterior disk, Koebe's growth and quarter bounds give a single
small step for two sufficiently close targets, uniformly over every
preimage and every depth. Preconnectedness propagates this statement
to any two points outside the filled set.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Separation
noncomputable section


variable {ι : Type} {A B D S K U V : Set ℂ} {p b x y z c : ℂ}
variable {f g : ℂ → ℂ} {r R ε : ℝ} {a d e : ℂ × ℂ}


variable {L N n i j k m : ℕ} {w : ℕ → ℂ}

open Julia Expansion

public lemma short_step (h : c ∈ M) (a : 0 < r) (v : ball x r ⊆ (body c)ᶜ)
    (b : dist y x < r/256) : Follow c x y 1 := by
  intro n z e
  have t : misses c x r := by
    intro i q
    apply v q
    rw [← zero_start]
    exact forward (origin h) _
  obtain ⟨g,u,rfl⟩ := pullback a t e
  let w := (y-x)/(r:ℂ)
  have j : ‖w‖ < 1/256 := by
    unfold w
    rw [norm_div,← dist_eq_norm,Complex.norm_real,Real.norm_of_nonneg a.le,div_lt_iff₀ a]
    linarith
  have l : w ∈ disk := mem_ball_zero_iff.mpr (by linarith)
  refine ⟨g w,?_,Chain.one (fun q m ↦ ?_)⟩
  · rw [u.solves w l]
    unfold w
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr a.ne'),add_sub_cancel]
  have D : 0 < ‖deriv g 0‖ := norm_pos_iff.mpr
    (u.inj.deriv_ne_zero isOpen_ball Charts.center_mem (u.ana _ Charts.center_mem))
  have B : dist (g w) (g 0) < ‖deriv g 0‖/32 := by
    rw [dist_eq_norm]
    refine (Univalent.growth u.ana u.inj (by linarith : ‖w‖ < 1)).trans_lt ?_
    rw [div_lt_iff₀ (by nlinarith : 0 < (1-‖w‖)^2),div_mul_eq_mul_div]
    suffices ‖w‖ < (1-‖w‖)^2/32 from by
      simpa only [mul_div_assoc] using mul_lt_mul_of_pos_left this D
    nlinarith
  by_contra! k
  obtain ⟨w',l',rfl⟩ := koebe_quarter' u.ana u.inj
    (show q ∈ ball (g 0) (1*‖deriv g 0‖/4) from mem_ball.mpr (by linarith))
  have U := forward m n
  rw [point,u.solves _ l'] at U
  refine v (mem_ball.mpr ?_) U
  rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg a.le]
  exact mul_lt_of_lt_one_right a (mem_ball_zero_iff.mp l')

public lemma free_ball (h : x ∉ body c) : ∃ r : ℝ, 0 < r ∧
    ∀ᶠ a in 𝓝 c, ball x r ⊆ (body a)ᶜ := by
  obtain ⟨r,p,u⟩ := Metric.isOpen_iff.mp Tip.closed.isOpen_compl (c,x) h
  refine ⟨r,p,?_⟩
  filter_upwards [ball_mem_nhds c p] with a b y v using
    u (show (a,y) ∈ ball (c,x) r from mem_ball.mpr
      (by rw [Prod.dist_eq]; exact max_lt (mem_ball.mp b) (mem_ball.mp v)))

public theorem stable_follow (h : c ∈ M) (p : x ∉ body c) (q : y ∉ body c) :
    ∃ n, ∀ᶠ a in 𝓝 c, a ∈ M → Follow a x y n := by
  have d := Envelope.exterior (body_compact h) (Envelope.body_full c)
  refine d.induction₂' (fun x y ↦ ∃ n, ∀ᶠ a in 𝓝 c, a ∈ M → Follow a x y n) ?_ ?_ p q
  · intro z j
    obtain ⟨r,a,v⟩ := free_ball (c:=c) j
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z
      (show 0 < r/512 by positivity))] with w k
    have b := mem_ball.mp k
    refine ⟨⟨1,v.mono fun _ e t ↦ short_step t a e (by linarith)⟩,⟨1,?_⟩⟩
    filter_upwards [v] with c l t
    refine short_step t (half_pos a)
      (fun x m ↦ l (mem_ball.mpr ?_)) (by rw [dist_comm]; linarith)
    linarith [mem_ball.mp m,dist_triangle x w z]
  rintro _ _ _ _ _ _ ⟨i,s⟩ ⟨j,t⟩
  exact ⟨i+j,(s.and t).mono fun a r m ↦ (r.1 m).trans (r.2 m)⟩

public theorem follow (h : c ∈ M) (p : x ∉ body c) (q : y ∉ body c) :
    ∃ n, Follow c x y n := by
  obtain ⟨n,k⟩ := stable_follow h p q
  exact ⟨n,k.self_of_nhds h⟩

end
end MandelbrotArea.Periods.Renorm.Separation

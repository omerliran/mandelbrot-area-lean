module

public import MandelbrotArea.RamifiedExcess
public import MandelbrotArea.MarkedSchwarz
public import MandelbrotArea.UniqueOmission
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# A drop in distance against any branch missing the diagonal
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}

public lemma once_schwarz (s : Once f a a R) (p : 0 < R) (b : x ∈ ball a (R/2)) :
    R * dist (f x) 1 ≤ 2 * (toll 2 + 1) * dist x a := by
  have d : Core a R (R/2) (R/2) 2 := ⟨half_pos p,by linarith,by linarith⟩
  have k : MapsTo f (ball a (R/2)) (closedBall (f a) (toll 2 + 1)) := by
    intro z m
    have w := (s.bounds d (mem_closedBall_self (half_pos p).le)
      (ball_subset_closedBall m)).1
    rw [mem_closedBall,s.hit,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by rw [norm_one]; exact add_le_add_left w _)
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (s.ana.differentiableOn.mono (ball_subset_ball (half_le_self p.le))) k b
  rw [s.hit,div_mul_eq_mul_div,le_div_iff₀' (half_pos p)] at h
  linarith only [h]

public lemma different (s : Pull a R q f) (t : Pull a R i g)
    (m : x ∈ ball a R) (e : f x ≠ g x) (y) (v : y ∈ ball a R) : f y ≠ g y := by
  intro h
  rcases lt_trichotomy i q with l|rfl|l
  · apply s.simple_root l v
    change (quad y)^[i] (f y) = 0
    rw [h,t.ends _ v]
  · exact e (Route.identify (β := id) (convex_ball a R).isPreconnected continuousOn_id
      t.ana.continuousOn (fun _ b ↦ b) s (fun _ b ↦ t.ends _ b) v h x m)
  apply t.simple_root l v
  change (quad y)^[q] (g y) = 0
  rw [← h,s.ends _ v]

public lemma ratio_schwarz (s : Marked.Based a R q f) (t : Pull a R i g)
    (u : ∀ y ∈ ball a R, g y ≠ y) (v : x ∈ ball a (Marked.windowRadius R/2)) :
    Marked.windowRadius R * dist x (f x) ≤
      2*(toll 2+1)*dist x a * dist (g x) x := by
  have p := Marked.window_pos s.pos
  have a₀ := mem_ball_self (x := a) s.pos
  have k := different s.pull t a₀ (by rw [s.base]; exact (u _ a₀).symm)
  have d := Marked.window_sub (a := a) s.pos
  let G (y) := (g y-f y)/(g y-y)
  have l : Once G a a (Marked.windowRadius R) := by
    refine ⟨fun z m ↦ ((t.ana _ (d m)).sub (s.pull.ana _ (d m))).div
      ((t.ana _ (d m)).sub analyticAt_id) (sub_ne_zero.mpr (u _ (d m))),
      fun z m ↦ div_ne_zero (sub_ne_zero.mpr (k _ (d m)).symm)
        (sub_ne_zero.mpr (u _ (d m))),?_,?_⟩
    · unfold G
      rw [s.base,div_self (sub_ne_zero.mpr (u _ a₀))]
    intro z m e
    exact (s.unique m (sub_right_inj.mp
      ((div_eq_one_iff_eq (sub_ne_zero.mpr (u _ (d m)))).mp e))).symm
  have o := once_schwarz l p v
  have n := sub_ne_zero.mpr (u _ (d (ball_subset_ball (half_le_self p.le) v)))
  unfold G at o
  rw [dist_eq_norm,div_sub_one n,show g x-f x-(g x-x) = x-f x by ring,norm_div,
    ← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr n),← dist_eq_norm,← dist_eq_norm] at o
  exact o

end
end MandelbrotArea.Periods.Ramified

module

public import MandelbrotArea.SpecificExtension
import Mathlib.Analysis.Complex.RealDeriv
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

/-!
# Reflection and orientation of the marked root on real disks
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

open Renorm.Visits.Punctures.Contacts Schottky
open scoped ComplexConjugate
variable {R r b y : ℝ} {n j m : ℕ} {g : ℂ → ℂ} {u : ℂ}

public lemma reflect_points (x z : ℂ) (n : ℕ) :
    (quad (conj x))^[n] (conj z) = conj ((quad x)^[n] z) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',quad,quad,ih,map_add,map_pow]

public lemma reflected_ball (x : ℝ) (h : u ∈ ball (x:ℂ) R) : conj u ∈ ball (x:ℂ) R := by
  rw [mem_ball,dist_eq_norm] at h ⊢
  rwa [← Complex.norm_conj (u-_),map_sub,Complex.conj_ofReal] at h

public lemma reflected_root (p : 0 < R) (h : Pull t R n g) (d : conj (g t) = g t)
    (l : u ∈ ball (t:ℂ) R) : g (conj u) = conj (g u) := by
  have b : Continuous (conj : ℂ → ℂ) := Complex.continuous_conj
  refine Route.identify (β:=conj) (Z:=fun z ↦ conj (g z))
    (convex_ball (t:ℂ) R).isPreconnected b.continuousOn
    (b.comp_continuousOn h.ana.continuousOn) (fun _ w ↦ reflected_ball _ w)
    h ?_ (mem_ball_self p) (by rw [Complex.conj_ofReal,d]) u l
  intro z v
  rw [reflect_points,h.ends _ v,map_zero]

public lemma real_root (p : 0 < R) (h : Pull t R n g) (d : conj (g t) = g t)
    (l : (b:ℂ) ∈ ball (t:ℂ) R) : ((g b).re:ℂ) = g b := by
  have w := congrArg Complex.im (reflected_root p h d l)
  rw [Complex.conj_ofReal,Complex.conj_im] at w
  exact Complex.ext rfl (by rw [Complex.ofReal_im];linarith)

public lemma real_crossing (h : Pull t R n g)
    (l : (b:ℂ) ∈ ball (t:ℂ) R) (e : g b = b) : 0 < 1 - (deriv g b).re := by
  have m := Marked.first_hit h l e
  have f := Transverse.center_positive m.hit m.earlier
  have v := mem_ball.mp l
  let r := R - dist (b:ℂ) t
  have a : 0 < r := sub_pos.mpr v
  have k : Pull b r n g := Route.restrict h
    (ball_subset_ball' (by unfold r; linarith))
  have q := k.crossing_at (k:=0) a e (by simpa using m.earlier)
  simp only [Nat.zero_add,critical,deriv_id,show dyn (b:ℂ) 0 = 1 from rfl,one_mul] at q
  have z : (d b (n+1):ℂ) = dyn b n := coe_d b (n+1)
  rw [← coe_u,← z] at q
  have w := congrArg Complex.re q
  simp only [Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re,Complex.one_re] at w
  rw [w] at f
  exact pos_of_mul_pos_right (by linarith only [f] : 0 < d b (n+1)^2 * (1-(deriv g b).re))
    (sq_nonneg _)

end
end MandelbrotArea.Rigidity.Segment

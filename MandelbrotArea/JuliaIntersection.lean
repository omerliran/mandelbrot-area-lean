module

public import MandelbrotArea.JuliaCuts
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
# Intersections of subcontinua

Two disjoint closed pieces of the intersection would force the
imaginary part of a square to change sign. The real and imaginary
parts of its continuous square root have constant signs along
the two respective continua, giving a contradiction.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip

public lemma sign {g : ℂ → ℝ} (k : IsPreconnected K) (u : ContinuousOn g K)
    (v : ∀ z ∈ K, g z ≠ 0) (a : x ∈ K) (b : y ∈ K) : 0 < g x * g y := by
  have m (x y) (hx : x ∈ K) (hy : y ∈ K) (l : g x < 0) (r : 0 < g y) : False := by
    obtain ⟨z,hz,e⟩ := k.intermediate_value hx hy u (show (0:ℝ) ∈ Icc (g x) (g y)
      from ⟨l.le,r.le⟩)
    exact v _ hz e
  rcases lt_or_gt_of_ne (v x a) with i|i <;> rcases lt_or_gt_of_ne (v y b) with j|j
  · exact mul_pos_of_neg_of_neg i j
  · exact (m x y a b i j).elim
  · exact (m y x b a j i).elim
  · exact mul_pos i j

public lemma square_sign (a : IsPreconnected U) (b : IsPreconnected V) (u : Continuous f)
    (v : ∀ x ∈ U, 0 < (f x ^ 2).re) (w : ∀ x ∈ V, (f x ^ 2).re < 0 ∨ (f x ^ 2).im ≠ 0)
    (l : x ∈ U ∩ V) (m : y ∈ U ∩ V) : 0 < (f x ^ 2).im * (f y ^ 2).im := by
  have d := sign a (Complex.continuous_re.comp u).continuousOn (by
    intro z hz e
    change (f z).re = 0 at e
    have g := v z hz
    rw [pow_two,Complex.mul_re,e] at g
    nlinarith [sq_nonneg (f z).im]) l.1 m.1
  have g := sign b (Complex.continuous_im.comp u).continuousOn (by
    intro z hz e
    change (f z).im = 0 at e
    have t := w z hz
    simp only [pow_two,Complex.mul_re,Complex.mul_im,e,mul_zero,zero_mul,sub_zero,
      add_zero,ne_eq,not_true_eq_false,or_false] at t
    nlinarith [sq_nonneg (f z).re]) l.2 m.2
  simp only [comp_apply] at d g
  rw [pow_two,pow_two,Complex.mul_im,Complex.mul_im]
  convert mul_pos (by norm_num : (0:ℝ) < 4) (mul_pos d g) using 1
  ring

public theorem Shrinking.inter (h : Shrinking c) (e : interior (body c) = ∅)
    (A : IsCompact U) (a : IsPreconnected U) (u : U ⊆ body c)
    (B : IsCompact V) (b : IsPreconnected V) (v : V ⊆ body c) :
    IsPreconnected (U ∩ V) := by
  apply isPreconnected_closed_iff.mpr
  rintro P Q p q l ⟨x,m,i⟩ ⟨y,n,j⟩
  by_contra z
  have D : Disjoint (U ∩ V ∩ P) (U ∩ V ∩ Q) :=
    disjoint_left.mpr fun w t s ↦ z ⟨w,t.1,t.2,s.2⟩
  have H := A.inter_right B.isClosed
  obtain ⟨G,C,L,R,T,_⟩ := cones (H.inter_right p) (H.isClosed.inter q) D empty_thin
  have t : Disjoint U (V ∩ {z | G z = 0}) := by
    apply disjoint_left.mpr
    rintro w f ⟨g,d⟩
    exact (l ⟨f,g⟩).elim (fun s ↦ (L w ⟨⟨f,g⟩,s⟩).ne' d)
      (fun s ↦ (R w ⟨⟨f,g⟩,s⟩).ne d)
  obtain ⟨F,E,Y,Z,_,r⟩ := cones A (B.isClosed.inter
    (isClosed_eq C continuous_const)) t T
  obtain ⟨f,d,o,w,g,k⟩ := Shrinking.crossing h e A B E C r Y
    (fun x hx ↦ or_iff_not_imp_right.mpr fun s ↦ Z x ⟨hx,not_not.mp s⟩)
    (L x ⟨m,i⟩) (R y ⟨n,j⟩) u v m.1 n.1
  exact (square_sign a b d o w m n).not_ge (mul_nonpos_of_nonneg_of_nonpos g.le k.le)

public theorem inter (h : ReturnJet.finiteCritical c) (e : c ∉ centers)
    (A : IsCompact U) (a : IsPreconnected U) (u : U ⊆ body c)
    (B : IsCompact V) (b : IsPreconnected V) (v : V ⊆ body c) :
    IsPreconnected (U ∩ V) :=
  Shrinking.inter (finite_shrinking h e) (no_interior h e) A a u B b v

end
end MandelbrotArea.Periods.Renorm.Julia

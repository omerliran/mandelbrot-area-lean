module

public import MandelbrotArea.RamifiedInside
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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# A later increase of radius forces a small iterate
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

variable {η δ : ℝ}

public lemma fraction (l : Segment c a d L) (m : 0 < R)
    (w : dist c a ≤ (1+1/(2*L))*R) :
    dist (a+d) c < (1-1/(2*L))*R := by
  have p := one_pos.trans_le l.factor
  rw [l.length] at w
  rw [l.last]
  apply lt_of_mul_lt_mul_left _ p.le
  have t : L*(1+1/(2*L)) = L+1/2 := by field_simp
  have u : L*(1-1/(2*L)) = L-1/2 := by field_simp
  have q := mul_le_mul_of_nonneg_left w (sub_nonneg.mpr l.factor)
  rw [← mul_assoc L (1-1/(2*L)),u]
  rw [← mul_assoc (L-1) (1+1/(2*L))] at q
  have i : (L-1)*(1+1/(2*L)) = (L-1/2)-1/(2*L) := by
    linear_combination t
  rw [i] at q
  linarith only [q,mul_pos (show 0 < 1/(2*L) by positivity) m]

public lemma long_near (s : Marked.Based a (ε*dist c a) q f)
    (l : Segment c a d L) (e : ‖a‖ ≤ 2)
    (b : 2 ≤ ε*L) (m : 9 ≤ η^2*ε*L) :
    dist (a+d) (f (a+d)) ≤ η^2 := by
  have i := norm_pos_iff.mpr l.nz
  have j : dist (a+d) a = ‖d‖ := by rw [dist_eq_norm,add_sub_cancel_left]
  have u : a+d ∈ ball a (ε*dist c a) := by
    rw [mem_ball,j,l.length]
    linarith only [i,mul_le_mul_of_nonneg_right b i.le]
  have w := variation s.pos s.width e s.pull u
  rw [s.base,j] at w
  apply le_of_mul_le_mul_left _ s.pos
  have o := mul_le_mul_of_nonneg_left (dist_triangle_right (a+d) (f (a+d)) a) s.pos.le
  rw [j] at o
  have y := mul_le_mul_of_nonneg_right m i.le
  rw [mul_assoc _ L,← l.length] at y
  linarith only [o,w,y,mul_le_mul_of_nonneg_right s.width i.le]

public lemma radius_step (c z : ℂ) (n j : ℕ) :
    radius c z n (j+1) = radius c ((quad c)^[j] z) (n-j) 1 := by
  rw [radius,radius,iterate_succ_apply',iterate_one,Nat.sub_sub]

public lemma lift_image (s : Pull c R n g) (v : g c = z)
    (q' : n-j = q+1) (h : Pull c r q f)
    (u : f c = quad c ((quad c)^[j] z)) (d : R ≤ r)
    (b : x ∈ ball c R) : f x = quad x ((quad x)^[j] (g x)) := by
  have y := Rigidity.marks s (by omega : j ≤ n)
  rw [q'] at y
  have m := match_at (b := 0) h y d (by
    rw [iterate_one,u,← v]
    rfl) b
  exact m

end
end MandelbrotArea.Periods.Ramified

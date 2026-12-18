module

public import MandelbrotArea.RamifiedTravel
public import MandelbrotArea.RamifiedDistinct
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
# A regular segment up to the smaller disk at a collision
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

public structure Segment (c a d : ℂ) (L : ℝ) : Prop where
  factor : 1 ≤ L
  nz : d ≠ 0
  length : dist c a = L*‖d‖
  last : dist (a+d) c = (L-1)*‖d‖

public lemma segment (w : c ≠ a) (l : 1 ≤ L) : ∃ d, Segment c a d L := by
  have p := one_pos.trans_le l
  let d := (c-a)/(L:ℂ)
  have z := Complex.ofReal_ne_zero.mpr p.ne'
  have e : c-a = L*d := (mul_div_cancel₀ _ z).symm
  refine ⟨d,l,div_ne_zero (sub_ne_zero.mpr w) z,?_,?_⟩
  · rw [dist_eq_norm,e,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
  rw [dist_comm,dist_eq_norm,
    show c-(a+d) = ((L-1:ℝ):ℂ)*d by push_cast;linear_combination e,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr l)]

namespace Segment
variable (seg : Segment c a d L)
include seg

public lemma near (w : ‖u‖ = 3) : dist c (param a d u) ≤ (L+9)*‖d‖ := by
  have j := dist_triangle c a (param a d u)
  rw [seg.length,dist_comm a,param_dist,w] at j
  linarith only [j]

public theorem step (s : InfiniteReturns c) (p : 0 < n) (e : Slow c z n A B)
    (h : dist c a ≤ reach c z n) :
    ∃ g, Pull c (dist c a - ‖d‖/8) n g ∧ g c = z ∧
      a+d ∈ ball c (dist c a - ‖d‖/8) := by
  have w := norm_pos_iff.mpr seg.nz
  obtain ⟨g,b,u⟩ := regular_of_lt s p e.1 (R := dist c a - ‖d‖/8)
    (by linarith only [h,w])
  exact ⟨g,b,u,mem_ball.mpr (by rw [seg.length,seg.last];linarith only [w])⟩

end Segment

public lemma match_at (s : Pull c R q f) (t : Pull c r (q+1+b) g) (l : r ≤ R)
    (w : f c = (quad c)^[b+1] (g c)) (x : y ∈ ball c r) :
    f y = (quad y)^[b+1] (g y) := by
  have e : Pull c r q (Rigidity.point g (b+1)) := by
    have h := Rigidity.marks t (i := b+1) (by omega)
    rwa [show q+1+b-(b+1) = q by omega] at h
  exact Route.identify (β := id) (convex_ball c r).isPreconnected continuousOn_id
    e.ana.continuousOn (mapsTo_id _) (Route.restrict s (ball_subset_ball l))
    e.ends (mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp x))) w _ x

end
end MandelbrotArea.Periods.Ramified

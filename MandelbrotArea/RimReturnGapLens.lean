module

public import MandelbrotArea.RimReturnGapCircle
import Ray.Analytic.Log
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
# Agreement of two inverse charts on their common disk lens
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


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

@[expose] public def coord (y : ℂ) (R : ℝ) (z : ℂ) := (z-y)/(R:ℂ)

public lemma coord_inside (p : 0 < R) (z : ℂ) (h : z ∈ ball y R) :
    coord y R z ∈ disk := by
  rw [coord,Renorm.disk,mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,
    div_lt_one p,← dist_eq_norm]
  exact mem_ball.mp h

public lemma coord_at (P : Expansion.Pullback c y m R g) (k : v ∈ disk) :
    (quad c)^[m] (g v) ∈ ball y R ∧ coord y R ((quad c)^[m] (g v)) = v := by
  rw [P.solves _ k]
  refine ⟨?_,?_⟩
  · rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg P.pos.le]
    exact mul_lt_of_lt_one_right P.pos (mem_ball_zero_iff.mp k)
  rw [coord,add_sub_cancel_left,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr P.pos.ne')]

public lemma lens (P : Expansion.Pullback c y m R g) (Q : Expansion.Pullback c a m B G)
    (u : z ∈ disk) (w : v ∈ disk) (e : g z = G v) :
    EqOn (g ∘ coord y R) (G ∘ coord a B) (ball y R ∩ ball a B) := by
  let U := ball y R ∩ ball a B
  have h : IsOpen U := isOpen_ball.inter isOpen_ball
  have t : IsPreconnected U := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have L : AnalyticOnNhd ℂ (g ∘ coord y R) U := fun q x ↦
    (P.ana _ (coord_inside P.pos _ x.1)).comp (f:=coord y R)
      ((analyticAt_id.sub analyticAt_const).div_const)
  have F : AnalyticOnNhd ℂ (G ∘ coord a B) U := fun q x ↦
    (Q.ana _ (coord_inside Q.pos _ x.2)).comp (f:=coord a B)
      ((analyticAt_id.sub analyticAt_const).div_const)
  obtain ⟨j,o⟩ := coord_at P u
  obtain ⟨k,_⟩ := coord_at Q w
  rw [← e] at k
  have M : (quad c)^[m] (g z) ∈ U := ⟨j,k⟩
  apply L.eqOn_of_preconnected_of_eventuallyEq F t M
  have D := DiskMap.of_bij Q.ana ⟨mapsTo_image _ _,Q.inj,surjOn_image _ _⟩
  have I := D.openImage _ isOpen_ball Subset.rfl
  have N : (g ∘ coord y R) ((quad c)^[m] (g z)) ∈ G '' disk :=
    ⟨v,w,by rw [comp_apply,o,e]⟩
  filter_upwards [(L _ M).continuousAt.eventually (I.mem_nhds N),h.mem_nhds M] with x p b
  obtain ⟨q,r,f⟩ := p
  have E : (quad c)^[m] (G q) = x := by
    rw [f,comp_apply,P.solves _ (coord_inside P.pos _ b.1),coord,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr P.pos.ne'),add_sub_cancel]
  have J := (coord_at Q r).2
  rw [E] at J
  rw [← f,comp_apply,J]

public lemma lens_value (P : Expansion.Pullback c y m R g) (Q : Expansion.Pullback c a m B G)
    (p : z ∈ disk) (b : v ∈ disk) (e : g z = G v)
    (w : u ∈ disk) (h : (quad c)^[m] (g u) ∈ ball a B) :
    ∃ x ∈ disk, G x = g u ∧ B * ‖x‖ = dist ((quad c)^[m] (g u)) a := by
  obtain ⟨i,j⟩ := coord_at P w
  have L := lens P Q p b e ⟨i,h⟩
  rw [comp_apply,comp_apply,j] at L
  refine ⟨_,coord_inside Q.pos _ h,L.symm,?_⟩
  rw [coord,norm_div,Complex.norm_real,Real.norm_of_nonneg Q.pos.le,
    mul_div_cancel₀ _ Q.pos.ne',dist_eq_norm]

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

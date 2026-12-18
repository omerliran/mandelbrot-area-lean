module

public import MandelbrotArea.RimReturnGapLens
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
# Matching a central chart to the radial approach of an obstruction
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

public lemma approach (P : Expansion.Pullback c y m d f)
    (t : dist z y = d) (a : 0 < η) (b : η < 1) :
    ∃ u ∈ disk, ‖u‖ = 1-η ∧ dist ((quad c)^[m] (f u)) z = η*d := by
  let u : ℂ := ((1-η:ℝ):ℂ) * ((z-y)/(d:ℂ))
  have E : ‖u‖ = 1-η := by
    unfold u
    rw [norm_mul,norm_div,← dist_eq_norm,t,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg P.pos.le,Real.norm_of_nonneg (sub_pos.mpr b).le,
      div_self P.pos.ne',mul_one]
  have k : u ∈ disk := mem_ball_zero_iff.mpr (by rw [E];linarith only [a])
  refine ⟨u,k,E,?_⟩
  have j : y+(d:ℂ)*u-z = (η:ℂ)*(y-z) := by
    unfold u
    rw [mul_left_comm (d:ℂ),mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr P.pos.ne')]
    push_cast
    ring
  rw [P.solves _ k,dist_eq_norm,j,norm_mul,Complex.norm_real,Real.norm_of_nonneg a.le,
    ← dist_eq_norm,dist_comm,t]

public theorem slide (a : 0 < η) (b : η < 1) (l : m < n)
    (P : Expansion.Pullback c (critical n c) n d f) (z : f 0 = c)
    (Q : Expansion.Pullback c (critical n c) m R g) (w : g 0 = critical (n-m) c)
    (v₀ : v ∈ disk) (e : g v = c) (j : d = R*‖v‖)
    (H : Expansion.Pullback c (critical m c) m (4096*η*d) G) (p : G 0 = c) :
    ∃ u ∈ disk, ‖u‖ = 1-η ∧
      ∃ x ∈ disk, ‖x‖ = 1/4096 ∧ G x = (quad c)^[n-m] (f u) := by
  have k := (stop_distance Q v₀ e).trans j.symm
  obtain ⟨u,T,E,D⟩ := approach P k a b
  let F := (quad c)^[n-m] ∘ f
  have V : Expansion.Pullback c (critical n c) m d F := Backward.through P l.le
  have W : F 0 = g 0 := by unfold F;rw [comp_apply,z,w,critical_eq]
  have L : (quad c)^[m] (F u) ∈ ball (critical n c) R :=
    ball_subset_ball (show d ≤ R from j.le.trans
      (mul_le_of_le_one_right Q.pos.le (mem_ball_zero_iff.mp v₀).le)) (coord_at V T).1
  obtain ⟨s,i,q,_⟩ := lens_value V Q origin origin W T L
  have M : dist ((quad c)^[m] (g s)) (critical m c) = η*d := by
    rw [q,show F u = (quad c)^[n-m] (f u) from rfl,← iterate_add_apply,Nat.add_sub_of_le l.le]
    exact D
  have A := P.pos
  have N : (quad c)^[m] (g s) ∈ ball (critical m c) (4096*η*d) := by
    rw [mem_ball,M]
    linarith only [mul_pos a A]
  obtain ⟨x,X,Y,Z⟩ := lens_value Q H v₀ origin (e.trans p.symm) i N
  rw [M] at Z
  refine ⟨u,T,E,x,X,?_,Y.trans q⟩
  apply le_antisymm
  · apply le_of_mul_le_mul_left _ H.pos
    linarith only [Z]
  apply le_of_mul_le_mul_left _ H.pos
  linarith only [Z]

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

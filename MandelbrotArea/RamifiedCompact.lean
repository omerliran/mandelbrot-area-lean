module

public import MandelbrotArea.RamifiedSegment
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
# Score control with an arbitrarily small relative margin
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

public theorem shifted (α : 0 < A) (β : 1 ≤ B) (l : 1 ≤ L) :
    ∃ W : ℝ, 0 < W ∧ ∀ {c a d z : ℂ} {n : ℕ},
      InfiniteReturns c → Segment c a d L → 0 < n → Slow c z n A B →
      dist c a ≤ reach c z n →
      ∃ g, Pull c (dist c a - ‖d‖/8) n g ∧ g c = z ∧
      a+d ∈ ball c (dist c a - ‖d‖/8) ∧
      ∀ {F : ℂ → ℂ} {q b : ℕ}, q+1+b = n →
        Single a (64*‖d‖) q b F → F (a+d) = (quad (a+d))^[b+1] (g (a+d)) →
        dist c a * ‖centerDerivative a q‖ ≤ W := by
  have u := one_pos.trans_le l
  obtain ⟨A',B',a',b',o⟩ := travel (by positivity : 0 ≤ 8*L) α β
  obtain ⟨K,k,v⟩ := comparisons b'
  refine ⟨L*cost K A' (L+9)+1,by unfold cost; positivity,?_⟩
  intro c a d z n s w p h r
  obtain ⟨g,b₁,j,m⟩ := w.step s p h r
  have t := norm_pos_iff.mpr w.nz
  have y := w.length
  have x := w.last
  obtain ⟨q',e⟩ := o (y := a+d) s.exceptional_mem.2 p b₁
    (by positivity : 0 < ‖d‖/8)
    (r := dist (a+d) c) (by linarith only [y,x]) (by linarith only [t,y])
    (by rw [j]; exact h.2.1) (by rw [j]; exact h.2.2) (mem_closedBall.mpr le_rfl)
  refine ⟨g,b₁,j,m,?_⟩
  rintro F q b rfl a₀ w₀
  obtain ⟨y₀,h₀,l₀,u₀⟩ := a₀.construct w.nz le_rfl w₀
  have p' : 0 < 64*‖d‖ := by positivity
  have q₀ := a₀.first p'
  obtain ⟨H,i,j'⟩ := Sublevel.exact_center q₀
  have n₀ : NoShort a b := by
    have n' := before H (Dirichlet.center_in H)
    rw [i,j'] at n'
    exact n'.weaken (by have := a₀.short p';omega)
  have c₀ := estimate_near h₀ q₀ n₀ u₀ (by positivity : 0 ≤ L+9) s.exceptional_mem.2
    (fun _ ↦ w.near) w.nz k (v h₀ (by rwa [param_one,l₀])) a'
    (by rwa [slope,param_one,l₀])
  rw [w.length,mul_assoc]
  exact (mul_le_mul_of_nonneg_left c₀ u.le).trans (le_add_of_nonneg_right zero_le_one)

end
end MandelbrotArea.Periods.Ramified

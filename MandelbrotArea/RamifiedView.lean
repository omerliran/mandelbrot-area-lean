module

public import MandelbrotArea.RamifiedSheet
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
# Uniform comparison along a terminal portion of the radius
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

public theorem observations_marked (α : 0 < A) (β : 1 ≤ B) (l : 1 ≤ L) :
    ∃ A' B' : ℝ, 0 < A' ∧ 1 ≤ B' ∧ ∀ {c a d z : ℂ} {n : ℕ} {H : ↑components} {R : ℝ},
      InfiniteReturns c → Segment c a d L → Slow c z n A B →
      Stops c z n H → (central H).val = a → 3*‖d‖ ≤ R/2 → R ≤ 1 →
      (∃ f, Pull a R (period H-1) f ∧ f a = a) →
      ∃ q b f, n = q+1+b ∧ period H = q+1 ∧ Marked.Based a R q f ∧
        ∀ y ∈ ball (a+d) (‖d‖/8), ∃ u v, f y = quad y v ∧ Link y u v q b A' B' := by
  have l₀ := one_pos.trans_le l
  obtain ⟨A',B',k,j,o⟩ := travel (by positivity : 0 ≤ 16*L) α β
  refine ⟨A',B',k,j,?_⟩
  rintro c a d z n H R s seg h t rfl u v w
  let a := (central H).val
  have i : dist c a = reach c z n := t.dist_eq
  have p := (period_pos H).trans_le t.le
  obtain ⟨g,g₀,g₁,_⟩ := seg.step s p h i.le
  obtain ⟨r,m,q,G,D,m₀,t',a',g',e',f'⟩ := t.data
  let b := m-1
  have b₀ : m = b+1 := by unfold b; omega
  have n' : n = q+1+b := by omega
  have z₀ := norm_pos_iff.mpr seg.nz
  have r₀ : 0 < R := by linarith only [z₀,u]
  have e₀ : period H-1 = q := by omega
  rw [e₀] at w
  obtain ⟨F,h₀,h₁⟩ := w
  refine ⟨q,b,F,n',a',⟨r₀,v,h₀,h₁⟩,?_⟩
  intro y m
  have t₀ : dist c a < r := i.trans_lt D
  have d' := seg.last
  have x : dist y (a+d) < ‖d‖/8 := mem_ball.mp m
  have h₂ : dist y c + 7*(‖d‖/16) ≤ dist c a - ‖d‖/8 := by
    linarith only [dist_triangle y (a+d) c,x,d',seg.length,z₀]
  have r' : dist c a - ‖d‖/8 ≤ r := by linarith only [z₀,t₀]
  have k' : y ∈ ball c (dist c a - ‖d‖/8) := mem_ball.mpr (by linarith only [z₀,h₂])
  have w₀ : y ∈ ball a R := by
    have x' : dist (a+d) a = ‖d‖ := by rw [dist_eq_norm,add_sub_cancel_left]
    exact mem_ball.mpr (by linarith only [dist_triangle y (a+d) a,x,u,x',z₀])
  have h₃ := agree g' h₀ (f'.trans h₁.symm) (mem_ball.mpr (by rwa [dist_comm]))
    (ball_subset_ball r' k') w₀
  have h₄ := match_at g' (show Pull c (dist c a - ‖d‖/8) (q+1+b) g by rwa [← n'])
    r' (by rwa [g₁,← b₀]) k'
  obtain ⟨y₀,y₁⟩ := o (y := y) s.exceptional_mem.2 p g₀
    (by positivity : 0 < ‖d‖/16) h₂ (by linarith only [seg.length,z₀])
    (by rw [g₁]; exact h.2.1) (by rw [g₁]; exact h.2.2) (mem_closedBall.mpr le_rfl)
  rw [n'] at g₀ y₀ y₁
  rw [iterate_succ_apply'] at h₄
  exact ⟨_,_,h₃.symm.trans h₄,link g₀ k' y₀ y₁⟩

public theorem observations (α : 0 < A) (β : 1 ≤ B) (l : 1 ≤ L) :
    ∃ A' B' : ℝ, 0 < A' ∧ 1 ≤ B' ∧ ∀ {c a d z : ℂ} {n : ℕ} {H : ↑components} {R : ℝ},
      InfiniteReturns c → Segment c a d L → Slow c z n A B →
      Stops c z n H → (central H).val = a → 3*‖d‖ ≤ R/2 → R ≤ 1 →
      clear a R (period H-1) →
      ∃ q b f, n = q+1+b ∧ period H = q+1 ∧ Rigidity.Anchor a R q f ∧
        ∀ y ∈ ball (a+d) (‖d‖/8), ∃ u v, f y = quad y v ∧ Link y u v q b A' B' := by
  obtain ⟨A',B',k,j,o⟩ := observations_marked α β l
  refine ⟨A',B',k,j,?_⟩
  rintro c a d z n H R s seg h t rfl u v w
  have r₀ : 0 < R := by linarith only [norm_pos_iff.mpr seg.nz,u]
  have d₀ := (central_hit H).hit
  rw [critical_eq] at d₀
  obtain ⟨q,b,f,i,e,f₀,f₁⟩ := o s seg h t rfl u v (moving w le_rfl d₀ r₀)
  rw [e,Nat.add_sub_cancel] at w
  exact ⟨q,b,f,i,e,⟨f₀.pos,f₀.width,w,f₀.pull,f₀.base⟩,f₁⟩

end
end MandelbrotArea.Periods.Ramified

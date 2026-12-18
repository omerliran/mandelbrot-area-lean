module

public import MandelbrotArea.RimReturnGapWeighted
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
# One exceptional index suffices for all critical-value encounters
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

/-- At the closest visit to c in the range 1 to n inclusive,
another visit (allowed at time 0) lies within reciprocal factor κ. -/
@[expose] public def Paired (c x : ℂ) (n : ℕ) (κ : ℝ) : Prop :=
  ∃ q, 0 < q ∧ q ≤ n ∧
    (∀ l, 0 < l → l ≤ n → dist ((quad c)^[q] x) c ≤ dist ((quad c)^[l] x) c) ∧
    ∃ j, j ≤ n ∧ j ≠ q ∧ κ * dist ((quad c)^[j] x) c ≤ dist ((quad c)^[q] x) c

public lemma paired_start (h : 0 < n)
    (v : ∀ i < n, κ * dist x c ≤ dist ((quad c)^[i+1] x) c) : Paired c x n κ := by
  obtain ⟨i,m,u⟩ := Finset.exists_min_image (Finset.range n)
    (fun j ↦ dist ((quad c)^[j+1] x) c) ⟨0,Finset.mem_range.mpr h⟩
  have z := Finset.mem_range.mp m
  refine ⟨i+1,by omega,by omega,?_,0,by omega,by omega,v i z⟩
  rintro (_|l) p k
  · omega
  exact u l (Finset.mem_range.mpr (by omega))

public theorem single_size (s : NoShort c n) (p : 0 < d) (r : 0 < κ) (a : κ ≤ 1)
    (v : Paired c x n κ) (e : (quad c)^[n] x = y)
    (u : ∀ j < n, d ≤ dist ((quad c)^[j] x) y) :
    ∃ g, Route c y d n g ∧ Clear c y 1 n g ∧ g 0 = x ∧
      d * κ ≤ ‖mulAt c x n‖ * ‖deriv g 0‖ * price := by
  obtain ⟨q,l,b,w,j,m,f,J⟩ := v
  let ν := fun i ↦ if i=n-q then κ else 1
  have A (i : ℕ) (_ : i < n) : 0 < ν i ∧ ν i ≤ 1 := by
    unfold ν
    split
    · exact ⟨r,a⟩
    exact ⟨zero_lt_one,le_rfl⟩
  have V (i : ℕ) (t : i < n) (g : ℂ → ℂ) (h : Route c y d i g)
      (T : Clear c y 0 i g) (M : g 0 = (quad c)^[n-i] x)
      (z) (E : g z = c) : ν i ≤ 128*‖z‖ := by
    obtain ⟨P,L⟩ := A i t
    by_cases Q : i=n-q
    · exact relative h.sheet (h.misses_mark T e u m (by omega)) P L
        (by rw [M,show n-i=q by omega,show ν i=κ from ite_eq_left Q]; exact J) E
    exact relative h.sheet (h.misses_mark T e u b (by omega)) P L
      (by rw [M,show ν i=1 from ite_eq_right Q,one_mul]; exact w _ (by omega) (by omega)) E
  obtain ⟨g,B,K,h,t,z,Y,C₀,U⟩ := weighted_pull s p e u ν A V
  have Q : charge B*charge K ≤ price :=
    mul_le_mul (charge_bound Y) (charge_bound C₀) (charge_pos _).le (charge_pos _).le
  have H : (∏ i ∈ Finset.range n, ν i) = κ :=
    (Finset.prod_ite_eq' (Finset.range n) (n-q) (fun _ ↦ κ)).trans
      (ite_eq_left (Finset.mem_range.mpr (by omega)))
  rw [H] at U
  exact ⟨g,h,t,z,U.trans (mul_le_mul_of_nonneg_left Q (by positivity))⟩

public theorem single_inverse (s : NoShort c n) (p : 0 < d) (r : 0 < κ) (a : κ ≤ 1)
    (v : Paired c x n κ) (e : (quad c)^[n] x = y)
    (u : ∀ j < n, d ≤ dist ((quad c)^[j] x) y) :
    Backward.Inverse c y x n (d*κ/(4*price)) := by
  obtain ⟨g,h,_,z,l⟩ := single_size s p r a v e u
  have t := price_pos
  rw [← z] at l ⊢
  apply h.encloses (by positivity)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [l]

public theorem single_ratio (s : NoShort c n) (r : 0 < κ) (a : κ ≤ 1)
    (v : Paired c x n κ)
    (u : ∀ j < n, d ≤ dist ((quad c)^[j] x) ((quad c)^[n] x))
    (l : 0 < k) (b : k ≤ n) :
    d * κ ≤ 12*price*‖mulAt c x n‖*dist x ((quad c)^[k] x) := by
  have T := price_pos
  by_cases p : 0 < d
  · obtain ⟨g,h,w,z,L⟩ := single_size s p r a v rfl u
    have F := h.prefix_width w s p l b
    rw [z] at F
    linarith only [L,mul_le_mul_of_nonneg_left F
      (mul_nonneg T.le (norm_nonneg (mulAt c x n)))]
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt p) r.le).trans (by positivity)

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

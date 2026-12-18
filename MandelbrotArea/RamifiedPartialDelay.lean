module

public import MandelbrotArea.RamifiedPartial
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
# Waiting past every bounded shift of the clear period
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

/-- If only periods through m are excluded, all relevant roots within a fixed
number of levels of m still move analytically, after shrinking the disk. -/
public theorem partial_delay :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {a x c : ℂ} {m q b N : ℕ} {R T η K : ℝ} {f},
      Marked.Based a R q f → 0 < dist x a → 3*dist x a ≤ R/2 →
      4*dist x a ≤ Marked.windowRadius (R/2) →
      Initial c N η → dist a c < η → R ≤ η → 0 < m → m ≤ q → q ≤ m+N →
      ‖a‖ ≤ 2 → T ≤ 1 → 16*R ≤ η*T → clear a T m →
      L ≤ K → 4*(256*L+2) ≤ η*K →
      (∀ y ∈ ball x (dist x a/8), ∃ w, f y = quad y w ∧ Rapid y w m q b K) →
      m+N+1 < b := by
  obtain ⟨L,l,r⟩ := other_roots
  refine ⟨L,l,?_⟩
  intro a x c m q b N R T η K f s p t w h d e v j o u z b' g k i y
  have k₀ := l.trans k
  have k₁ : 4*2 ≤ η*K := by linarith only [i,l]
  have b₀ : ball x (dist x a/8) ⊆ ball a R :=
    ball_subset_ball' (by linarith only [t,p])
  have x₀ := mem_ball_self (x := x) (div_pos p (by norm_num : (0:ℝ)<8))
  have v₀ (x') (c' : x' ∈ ball a R) : ‖x'‖ ≤ 4 := by
    have b := dist_triangle x' a 0
    rw [dist_zero_right,dist_zero_right] at b
    linarith only [b,mem_ball.mp c',u,s.width]
  have y₀ (x') (c' : x' ∈ ball a R) : dist x' c < 3*η :=
    by linarith only [d,e,h.pos,mem_ball.mp c',dist_triangle x' a c]
  have J (i) (l' : i ≤ m+N) (c') (e' : c' ∈ ball x (dist x a/8)) :
      critical i c' ≠ 0 := by
    obtain ⟨w,_,a⟩ := y c' e'
    exact a.excludes k₀ h (y₀ _ (b₀ e')) (a.small v (v₀ _ (b₀ e')) k₁ h.pos) l'
  obtain ⟨w',a',o'⟩ := y _ x₀
  have t₁ : (256*L+2)*‖w'‖ < η := o'.small v (v₀ _ (b₀ x₀)) i h.pos
  apply o'.order h (y₀ _ (b₀ x₀)) l k t₁ j o
  intro n m' l' z' g' ne
  rcases lt_or_ge (dist z' x) η with l₀|l₀
  · have z₀ : ∃ F, Pull a R n F ∧ F x = z' := by
      rw [show n = m+(n-m) by omega] at g' ⊢
      exact h.extend (by omega) d u s.pos e z b' g (b₀ x₀) l₀ g'
    obtain ⟨G,G₀,G₁⟩ := z₀
    rw [← a',← G₁] at ne ⊢
    exact r s.pos s.width p t w rfl s.pull s.base (J _ o) (J _ l')
      G₀ (different s.pull G₀ (b₀ x₀) ne.symm)
  have t₂ : ‖w'‖ < η := by linarith only [t₁,mul_le_mul_of_nonneg_right l o'.nz.le,o'.nz]
  rw [dist_comm z'] at l₀
  rw [offset_sq,sq]
  exact (mul_le_of_le_one_right o'.nz.le (t₂.le.trans h.small)).trans
    (t₂.le.trans (l₀.trans (le_mul_of_one_le_left dist_nonneg l)))

end
end MandelbrotArea.Periods.Ramified

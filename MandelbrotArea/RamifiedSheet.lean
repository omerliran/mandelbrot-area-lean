module

public import MandelbrotArea.RamifiedFrame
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
# A disk on which the earlier part must encounter a critical value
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

/-- On a disk of radius one eighth of its distance to an obstruction, the
last preimage is marked by the same analytic function. -/
public structure Patch (a x : ℂ) (q b : ℕ) (R K : ℝ) (f : ℂ → ℂ) : Prop where
  anchor : Rigidity.Anchor a R q f
  dist_pos : 0 < dist x a
  size : 3*dist x a ≤ R/2
  window : 4*dist x a ≤ Marked.windowRadius (R/2)
  fast : ∀ y ∈ ball x (dist x a/8), ∃ z w, f y = quad y w ∧ Fast y z w q b K

public lemma Patch.misses (s : Patch a x q b R K f) (k : 1 ≤ K) :
    ∀ y ∈ ball x (dist x a/8), critical q y ≠ 0 := by
  intro y v
  obtain ⟨_,_,_,e⟩ := s.fast y v
  exact e.peer k

public theorem Patch.delay :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {a x : ℂ} {q b : ℕ} {R : ℝ} {f},
      Patch a x q b R K f → q+1 < b := by
  obtain ⟨K,k,h⟩ := compact_roots
  refine ⟨K,k,?_⟩
  intro a x q b R f s
  have m := s.anchor
  have t := h m.pos m.small s.dist_pos s.size s.window rfl m.free m.pull m.base (s.misses k)
  obtain ⟨z,w,e,l⟩ := s.fast x (mem_ball_self (div_pos s.dist_pos (by norm_num)))
  rw [e] at t
  obtain ⟨i,u,v,_⟩ := l.later k t
  omega

public lemma force (k : 1 ≤ K) (l : 0 ≤ L) (α : 0 < A) (β : 1 ≤ B)
    (e : 0 < ε) (v : ε ≤ 1/2) :
    ∃ W : ℝ, 0 < W ∧ ∀ {c a x z w : ℂ} {q b : ℕ} {R : ℝ} {f},
      c ∉ attracting → Rigidity.Anchor a R q f → NoShort a q →
      gapCost 4096 < R*‖centerDerivative a q‖ →
      x ≠ a → 64*dist x a ≤ Marked.windowRadius R → dist c a ≤ L*dist x a →
      10^98*(10^121*(256*K+2)^2/ε)*dist x a < R →
      Outside x q ε → f x = quad x w → Link x z w q b A B →
      W < dist c a*‖centerDerivative a q‖ → Fast x z w q b K := by
  have j : 0 < 128 + 2*A*B := by have := one_pos.trans_le β; positivity
  obtain ⟨W,p,t⟩ := last_bound l j
  refine ⟨W,p,?_⟩
  intro c a x z w q b R f s h u high d m i r o y g w'
  have h' : 1 ≤ 256*K+2 := by linarith only [k]
  have a' := earlier_size h u high e v h' r o y
  have z' : 1 ≤ 10^121*(256*K+2)^2/ε :=
    (le_div_iff₀ e).mpr (by linarith only [v,one_le_pow₀ h' (n := 2)])
  have b' : Hole x q (‖w‖^2) := by
    intro z e'
    obtain ⟨i,m,t'⟩ := e'
    obtain ⟨r₀,f₀⟩ := Preimages.nearest_exists
      (Marked.first_hit h.pull (mem_ball_self h.pos) h.base) (by omega) u
    have w₀ := f₀.point_drop h high z' r z ⟨i,m,t'⟩
    rw [y,dist_comm (quad x w),offset_sq] at w₀
    exact (le_mul_of_one_le_left (sq_nonneg _) z').trans w₀
  have n := early_comparable g.endpt b'
  have a₀ : 128+2*A*B < ‖mulAt x w (q+1)‖ :=
    lt_of_not_ge fun a ↦ w'.not_ge (t s h.pos h.small h.pull h.base d m i y n a)
  have j₀ : 0 < 2*A*B := by have := one_pos.trans_le β; positivity
  refine ⟨g.nz,g.endpt,g.prior,by linarith only [a₀,j₀],a',?_⟩
  by_contra! m'
  linarith only [g.charge m',a₀]

end
end MandelbrotArea.Periods.Ramified

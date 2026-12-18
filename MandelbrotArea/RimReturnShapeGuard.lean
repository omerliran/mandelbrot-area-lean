module

public import MandelbrotArea.RimReturnShapeRestore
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
# Transferring separation from a marked orbit to a central orbit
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

/-- On a chart with guarded central orbit and bounded center,
the whole compact subdisk is small compared with the original scale. -/
public theorem Missing.shape_move (a : Missing c) (u : r < 1) (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R i f g v}, 0 < R → R < δ → 0 < i → Chart c R i f g →
      (∀ j < i, R ≤ ‖(quad c)^[j] (g 0)‖) → ‖v‖ ≤ r → ‖g 0‖ ≤ 1024*R →
      dist (g v) (g 0) < ε*R := by
  have k := sub_pos.mpr u
  let M := 1024 / (ε*(1-r)^2)
  have h : ¬Repeats c M 1024 := fun z ↦ a ⟨_,_,by unfold M;positivity,by norm_num,z⟩
  unfold Repeats at h
  push Not at h
  obtain ⟨δ,d,w⟩ := h
  refine ⟨δ/1024,by positivity,?_⟩
  intro R i f g v o b t x q j l
  have G : M < ‖mulAt c (g 0) i‖ := by
    refine lt_of_not_ge fun m ↦ w i t _ (l.trans_lt (by linarith only [b]))
      ⟨(x.solves 0 origin).trans x.base,?_,m⟩
    exact fun n e ↦ l.trans (mul_le_mul_of_nonneg_left (q _ e) (by norm_num))
  have Y := (x.slope origin).le.trans (origin_bound x.target x.bound x.base)
  have N : 0 < ‖deriv g 0‖ :=
    norm_pos_iff.mpr (x.source.inj.deriv_ne_zero isOpen_ball origin (x.source.ana _ origin))
  have F := (mul_lt_mul_of_pos_right G N).trans_le Y
  unfold M at F
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at F
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (1-r))
  linarith only [F,small_move x.source u j]

public theorem Missing.shape_guard (a : Missing c) (u : r < 1) (p : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R i f g F v}, 0 < R → R < δ → 0 < i →
      Chart c R 0 F F → Chart c R i f g →
      (∀ j < i, R ≤ ‖(quad c)^[j] (g 0)‖) → ‖v‖ ≤ r →
      2*R ≤ ‖g v‖ → (∀ z ∈ disk, η*R ≤ dist (g v) (F z)) →
      R ≤ ‖g 0‖ ∧ g 0 ∉ F '' disk := by
  obtain ⟨δ,d,w⟩ := a.shape_move u (lt_min p one_pos)
  refine ⟨δ,d,?_⟩
  intro R i f g F v o b t x y q j l h
  constructor
  · by_contra! z
    have E := (w o b t y q j (by linarith only [z,o])).trans_le
      (mul_le_of_le_one_left o.le (min_le_right _ _))
    have N := dist_triangle (g v) (g 0) 0
    rw [dist_zero_right,dist_zero_right] at N
    linarith only [l,E,N,z]
  rintro ⟨z,m,e⟩
  have H := w o b t y q j (by rw [← e];exact (mem_ball_zero_iff.mp (x.bound m)).le)
  exact ((h _ m).trans_lt (e.symm ▸ H)).not_ge
    (mul_le_mul_of_nonneg_right (min_le_left _ _) o.le)

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

module

public import MandelbrotArea.RimReturnProduct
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
# Expansion at every interior point of an inverse disk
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

/-- The estimate uses the ratio between the initial and the least
modulus of the central orbit. The image disk can have any size. -/
public theorem Missing.compact (a : Missing c) (t : 1 ≤ B) (u : r < 1)
    (p : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {i d g v}, 0 < i → 0 < d → Chart c d i (linear d) g →
      ‖g 0‖ < δ → (∀ j < i, ‖g 0‖ ≤ B*‖(quad c)^[j] (g 0)‖) →
      ‖v‖ ≤ r → K * ‖deriv g 0‖ ≤ d ∧ K ≤ ‖mulAt c (g v) i‖ := by
  let M := K + 2*K/(1-r)^3
  have x := sub_pos.mpr u
  have z : ¬ Repeats c M B := fun e ↦ a ⟨_,_,by unfold M;positivity,t,e⟩
  unfold Repeats at z
  push Not at z
  obtain ⟨δ,b,e⟩ := z
  refine ⟨δ,b,?_⟩
  intro i d g v m y H q l k
  have j : M < ‖mulAt c (g 0) i‖ :=
    lt_of_not_ge fun o ↦ e i m _ q ⟨(H.solves 0 origin).trans H.base,l,o⟩
  have w := H.slope origin
  have f : deriv (linear d) 0 = (d:ℂ) := by
    change deriv (fun y : ℂ ↦ (d:ℂ)*y) 0 = (d:ℂ)
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℂ)).const_mul (d:ℂ)).deriv
  rw [f,Complex.norm_real,Real.norm_of_nonneg y.le] at w
  have t₁ : K ≤ M := le_add_of_nonneg_right (by positivity)
  have t₂ : 2*K/(1-r)^3 ≤ M := le_add_of_nonneg_left p.le
  refine ⟨(mul_le_mul_of_nonneg_right (t₁.trans j.le) (norm_nonneg _)).trans_eq w,?_⟩
  have s := slope_inside H y u k
  rw [← w] at s
  have r₀ := norm_pos_iff.mpr
    (H.source.inj.deriv_ne_zero isOpen_ball origin (H.source.ana _ origin))
  apply le_of_mul_le_mul_right _ r₀
  linarith only [s,mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (by positivity)).mp (t₂.trans j.le)) r₀.le]

public lemma absent (h : Chart c d i (linear d) g) (l : 0 < i) :
    (0:ℂ) ∉ g '' disk := by
  rintro ⟨w,v,b⟩
  have k := h.slope v
  have p := norm_pos_iff.mpr (h.target.inj.deriv_ne_zero isOpen_ball v
    (h.target.ana _ v))
  rw [← k] at p
  exact point_nonzero (norm_pos_iff.mp (pos_of_mul_pos_left p (norm_nonneg _))) 0 l b

public lemma compact_radius (h : Chart c d i (linear d) g) (l : 0 < i)
    (u : r < 1) (w : ‖v‖ ≤ r) :
    ‖g v‖ ≤ stretch r * ‖g 0‖ ∧ ‖g 0‖ ≤ stretch r * ‖g v‖ := by
  have t := stretch_mono (norm_nonneg _) w u
  have f := (h.source.outside (absent h l) (w.trans_lt u)).trans
    (mul_le_mul_of_nonneg_right t dist_nonneg)
  have k := (h.source.opposite (absent h l) (w.trans_lt u)).trans
    (mul_le_mul_of_nonneg_right t dist_nonneg)
  simpa only [dist_zero_right] using And.intro f k

/-- Expansion and small diameter on a fixed compact part of a disk.
The separation hypothesis concerns only the central orbit. -/
public theorem Missing.small_sheet (a : Missing c) (y : 0 < κ) (u : r < 1)
    (p : 0 < K) (l : 0 < L) (o : 0 < C) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R i d g v}, 0 < R → R < δ → 0 < i → 0 < d → d ≤ L*R →
      Chart c d i (linear d) g → (∀ j < i, κ*R ≤ ‖(quad c)^[j] (g 0)‖) →
      ‖v‖ ≤ r → ‖g v‖ ≤ C*R →
      K ≤ ‖mulAt c (g v) i‖ ∧
        ∀ w, ‖w‖ ≤ r → dist (g v) (g w) ≤ ε*R := by
  let B := 1 + stretch r*C/κ
  let A := K + 2*L/((1-r)^2*ε)
  have t : 0 ≤ stretch r := sq_nonneg _
  have f := sub_pos.mpr u
  have z : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have g₀ : 0 < B := zero_lt_one.trans_le z
  have h₀ : 0 < A := by unfold A;positivity
  obtain ⟨δ,b,E⟩ := a.compact z u h₀
  refine ⟨δ/(B*κ),by positivity,?_⟩

  intro R i d g v y₀ d₀ i₀ q j h s k m
  have G : ‖g 0‖ ≤ B*(κ*R) := by
    refine ((compact_radius h i₀ u k).2.trans
      (mul_le_mul_of_nonneg_left m t)).trans ?_
    unfold B
    field_simp
    linarith only [y]
  obtain ⟨v₀,D⟩ := E i₀ q h (G.trans_lt (by
    rw [← mul_assoc,mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp d₀))
    (fun n l₀ ↦ G.trans (mul_le_mul_of_nonneg_left (s n l₀) g₀.le)) k
  refine ⟨le_trans ?_ D,?_⟩
  · exact le_add_of_nonneg_right (by positivity)
  intro w x
  have c : 2*L/((1-r)^2*ε) ≤ A := le_add_of_nonneg_left p.le
  have H := (mul_le_mul_of_nonneg_right c (norm_nonneg _)).trans (v₀.trans j)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at H
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos f)
  have m₀ := le_of_mul_le_mul_left
    (show L*(2*‖deriv g 0‖) ≤ L*((1-r)^2*(ε*R)) by linarith only [H]) l
  linarith only [m₀,small_move h.source u k,small_move h.source u x,
    mul_le_mul_of_nonneg_left (dist_triangle_right (g v) (g w) (g 0)) (sq_nonneg (1-r))]

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

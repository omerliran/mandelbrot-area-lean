module

public import MandelbrotArea.AnnularLoad
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Angle-independent coverage from return distances

The sequence of periods starts at one. For q' = q(m+1), all m
intermediate q-step returns must have normalized modulus in [0.85, 2.5].
The next block supplies the final bound. No parameter derivative,
relative angle, or preselected itinerary enters the hypothesis.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


public structure Bands (c : ℂ) (q m : ℕ → ℕ) : Prop where
  base : q 0 = 1
  next : ∀ j, q (j+1) = q j * (m j + 1)
  annuli : ∀ j, Band c (q j) (m j)

namespace Bands

variable {c : ℂ} {q m : ℕ → ℕ} (h : Bands c q m)
include h

public lemma first (j : ℕ) :
    17/20 ≤ ‖mark c (q j) 1‖ ∧ ‖mark c (q j) 1‖ ≤ 5/2 :=
  (h.annuli j).positions 0 (lt_of_lt_of_le (by decide) (h.annuli j).length)

public lemma window (j : ℕ) : ∃ W : Window, W.q = q j ∧ W.Good ∧ c ∈ W.box := by
  induction j with
  | zero =>
    have t := (h.first 0).2
    rw [h.base] at t
    have v : ‖c‖ ≤ 5/2 := by simpa [mark,dyn,orbit,quad] using t
    exact ⟨Window.unit,h.base.symm,Window.unit_good,c,mem_closedBall_zero_iff.mpr
      (v.trans (by norm_num)),by simp [Window.param,Window.unit]⟩
  | succ j ih =>
    obtain ⟨W,k,g,a⟩ := ih
    have b := h.annuli j
    have t := (h.first (j+1)).2
    rw [h.next] at t
    rw [← k] at b t
    obtain ⟨Y,u⟩ := (b.check g a t).refine g a
    exact ⟨Y,by rw [u.periods,k,h.next],u.child,u.contains⟩

public theorem verified : BlockData.Successive c q m := by
  refine ⟨h.base,h.next,fun j ↦ ?_⟩
  obtain ⟨W,k,g,a⟩ := h.window j
  have b := h.annuli j
  have t := (h.first (j+1)).2
  rw [h.next] at t
  rw [← k] at b t ⊢
  exact b.check g a t

public theorem coverage : c ∈ exceptional ∧ PrimitiveInfinite c ∧ Ample c :=
  h.verified.coverage

public theorem uniform : ∃ U : ℕ → ↑components, Injective U ∧
    ∀ j, period (U j) = q j ∧ dist c (central (U j)).val ^ 2 * π ≤ 40*volume.real (U j).val :=
  h.verified.uniform

end Bands

public lemma Window.Good.core_upper {W : Window} {s : ℂ} (g : W.Good)
    (p : ‖s‖ ≤ 3) (v : 0 ∈ W.little (W.param s)) (i : ℕ) :
    ‖mark (W.param s) W.q (i+1)‖ ≤ 5/2 := by
  have h (n : ℕ) : ‖W.Z s n‖ ≤ 3 := by
    have e := W.mem_phase.mp (v (n+1))
    rw [← mul_zero W.r,W.orbit_blocks,← W.spine_sq,zero_pow (by decide : 2 ≠ 0),norm_mul,
      mul_comm (3:ℝ)] at e
    exact (mul_le_mul_iff_right₀ W.pos_r).mp e
  have b := g.value (p.trans (by norm_num)) ((h i).trans (by norm_num : (3:ℝ) ≤ 4))
  rw [Window.F,← W.Z_sq] at b
  have l : ‖W.Z s i^2‖ ≤ 6001/1000 := by
    have e := norm_sub_le (s+W.Z s i^2) s
    rw [add_sub_cancel_left] at e
    have t := norm_sub_norm_le (s+W.Z s i^2) (W.Z s (i+1))
    rw [norm_sub_rev] at t
    linarith [h (i+1)]
  rw [norm_pow] at l
  have t : ‖W.Z s i‖ ≤ 49/20 := by nlinarith
  rw [Window.position]
  exact (mul_le_mul (g.V0 p).2 t (norm_nonneg _) (by norm_num)).trans (by norm_num)

public lemma Pattern.upper {b : ℕ → ℕ} {c : ℂ} (p : Pattern b c) (j i : ℕ) :
    ‖mark c (periods b j) (i+1)‖ ≤ 5/2 := by
  obtain ⟨T,a,t,h⟩ := p.realizes
  have e := Nest.periods_eq a t j
  have d := Nest.stays h j
  obtain ⟨s,f,v⟩ := Nest.normalized h j
  rw [f] at d
  rw [f,← e]
  exact (T.good j).core_upper (v.trans (by norm_num)) d i

public theorem Pattern.bands {b : ℕ → ℕ} {c : ℂ} (p : Pattern b c) :
    Bands c (periods b) (fun j ↦ b j + 1) := by
  refine ⟨rfl,fun _ ↦ rfl,fun j ↦ ⟨by linarith [p.long j],?_⟩⟩
  intro i t
  have k := p.test j
  cases i with
  | zero =>
    have h := norm_sub_norm_le (-(2:ℂ)) (mark c (periods b j) 1)
    rw [norm_sub_rev,norm_neg,show ‖(2:ℂ)‖=2 by norm_num] at h
    exact ⟨by linarith [k.entry],k.next⟩
  | succ i =>
    have a := k.follow i (Nat.lt_of_succ_lt_succ t)
    have l := norm_sub_norm_le (2:ℂ) (mark c (periods b j) (i+2))
    rw [norm_sub_rev,show ‖(2:ℂ)‖=2 by norm_num] at l
    exact ⟨by linarith,p.upper j _⟩

public theorem bands_null : volume {c : ℂ | ∃ q m, Bands c q m} = 0 := by
  refine measure_mono_null ?_ BlockData.null
  rintro c ⟨q,m,h⟩
  exact ⟨q,m,h.verified⟩

end
end MandelbrotArea.Periods.Renorm

module

public import MandelbrotArea.StripBarrierBounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# One turn on the matched strip
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {B D S : Layout Idx} {i j : Idx} {X Y : Side S}
  {a b c p q ε δ : ℝ} {α : Idx → ℝ} {f g F : ℂ → ℂ} {x y z : ℂ} {n : ℤ}
/-- A single physical turn of the later disk splits into an integral
number of original turns at height one quarter. Positivity forces
both integers to be one. -/
public theorem LowMatch.one_turn (d : LowMatch B D i a f) (l : a < 1/4)
    (u : 3/4 < b) (w : StripWindow f (B.width i) (n*D.width i) a b) : n = 1 := by
  have line (x : ℂ) (h : x.im = 1/4) :
      ∃ z ∈ band 1, z ∈ band (1/2) ∧ f z = x := by
    have m : x ∈ {z : ℂ | a ≤ z.im ∧ z.im ≤ b} :=
      ⟨l.le.trans_eq h.symm,by linarith⟩
    obtain ⟨z,v,r⟩ := w.fill m
    have k := w.lower v
    rw [r,h] at k
    refine ⟨z,v,⟨v.1,?_⟩,r⟩
    linarith [mul_lt_mul_of_pos_right u v.1]
  let x := hline (1/4) 0
  have ex : x.im = 1/4 := hline_im _ _
  have vx : x ∈ band 1 := ⟨by rw [ex]; norm_num,by rw [ex]; norm_num⟩
  obtain ⟨y,k,r,s⟩ := line x ex
  obtain ⟨z,m,g,h⟩ := line (x+D.width i) (by simp [ex])
  have phys : B.strip i z = B.strip i y := by
    rw [← d.over _ m,← d.over _ k,h,s]
    exact (D.turn i).project_step D.cover vx
  obtain ⟨j,e⟩ := (B.fibers i g r).mp phys
  have eq : (j:ℂ)*((n:ℝ)*D.width i:ℝ) = (D.width i:ℂ) := by
    rw [e,w.int_step k,s] at h
    exact add_left_cancel h
  have mul : j*n = 1 := by
    have v : (D.width i:ℂ) ≠ 0 := by exact_mod_cast (D.width_pos i).ne'
    rw [Complex.ofReal_mul,Complex.ofReal_intCast,← mul_assoc] at eq
    have i₀ : (j:ℂ)*(n:ℂ) = 1 := mul_right_cancel₀ v (eq.trans (one_mul _).symm)
    exact_mod_cast i₀
  have p : (0:ℝ) < n := pos_of_mul_pos_left w.positive (D.width_pos i).le
  have n₀ : 0 < n := by exact_mod_cast p
  have j₀ : 0 < j := pos_of_mul_pos_left (by rw [mul]; decide) n₀.le
  have bound : n ≤ j*n := le_mul_of_one_le_left n₀.le (by omega)
  omega

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface

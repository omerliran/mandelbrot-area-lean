module

public import MandelbrotArea.RadialSumLogDiskContrast
public import MandelbrotArea.AllSatellites
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The fixed-circle response on every attracting layer
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate Classical

namespace MandelbrotArea.Periods.RadialSum.LogDisk
noncomputable section

open NeutralCycle Arc
open Real (circleAverage)
variable {U V : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g : ℂ → ℂ} {r s x y B : ℝ}
public theorem sinks_orbit (t : Attracts c z p) (b : 0 < k) :
    (sinks c (p*k)).toFinset = (Finset.range p).image (fun i ↦ point c z i) := by
  have u := Nat.mul_pos t.pos b
  ext w
  rw [sinks_iff u,Finset.mem_image]
  constructor
  · intro e
    obtain ⟨i,d,g⟩ := t.same_orbit e
    exact ⟨i,Finset.mem_range.mpr d,g⟩
  rintro ⟨i,_,rfl⟩
  have f : IsPeriodicPt (quad c) p z := t.fix
  have h : point c (point c z i) p = point c z i := (f.apply_iterate i).eq
  refine ⟨u,((f.apply_iterate i).mul_const k).eq,_,(state _ _ _).2,?_⟩
  change ‖mulAt c (point c z i) (p*k)‖ < 1
  rw [weight_pow h,weight_turn t.pos (show point c z p = z from t.fix),norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (mulAt_small t) b.ne'

public theorem multiple (a : c ∈ layer p) (t : Attracts c z p) (b : 0 < k) :
    contrast (p*k) c = (p:ℝ) * clip (‖mulAt c z p‖^k) := by
  have h : Set.InjOn (fun i ↦ point c z i) ↑(Finset.range p) := by
    have y := iterate_injOn_Iio_minimalPeriod (f:=quad c) (x:=z)
    rw [layer_minimal a t] at y
    exact y.mono fun i e ↦ Finset.mem_range.mp e
  rw [contrast_sum (Nat.mul_pos t.pos b),sinks_orbit t b,Finset.sum_image h]
  have f : point c z (p*k) = z := (show IsPeriodicPt (quad c) p z from t.fix).mul_const k
  simp only [weight_turn (Nat.mul_pos t.pos b) f,weight_pow (show point c z p = z from t.fix),
    norm_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

public lemma absent (u : 0 < n) (t : c ∉ test n) : contrast n c = 0 := by
  rw [contrast_sum u]
  exact Finset.sum_eq_zero fun z e ↦ (t (mem_test.mpr ⟨z,(sinks_iff u).mp e⟩)).elim

public lemma off_layer (u : 0 < n) (a : c ∈ layer p) (t : ¬p ∣ n) :
    contrast n c = 0 :=
  absent u fun e ↦ t (((test_of_layer a n).mp e).2)

end
end MandelbrotArea.Periods.RadialSum.LogDisk

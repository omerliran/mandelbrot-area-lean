module

public import MandelbrotArea.AreaIncrements
public import MandelbrotArea.Moments
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A one-dimensional quadrature for all periods at once

The numerator has a fixed finite arithmetic expression. The function
uses one floor index and one geometric factor, with all changes of
formula confined to the reciprocal integers. Integrability at zero
follows from the nonnegative area increments.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.ArithmeticTerm
noncomputable section

open Periods

/-- Multiply the n-th mass by the reciprocal length of its interval. -/
@[expose] public def numerator (d : ℕ → ℕ) (k : ℕ) := k*(k+1)*d (k-1)

@[expose] public def height (u : ℕ → ℕ) (x : ℝ) : ℝ :=
  (u ⌊x⁻¹⌋₊ : ℝ) / 4^⌊x⁻¹⌋₊

@[expose] public def quadrature (u : ℕ → ℕ) : ℝ :=
  ∫ x in Ioc (0:ℝ) 1, height u x

@[expose] public noncomputable def Term.numerator_of {d : ℕ → ℕ} (w : Term d) : Term (numerator d) :=
  (Term.input.mul (Term.input.add (.const 1))).mul (w.comp (Term.input.sub (.const 1)))

private def strip (n : ℕ) := Ioc ((n:ℝ)+2)⁻¹ ((n:ℝ)+1)⁻¹

private lemma strip_floor {x : ℝ} {n : ℕ} (h : x ∈ strip n) :
    ⌊x⁻¹⌋₊ = n+1 := by
  have p := (show 0 < ((n:ℝ)+2)⁻¹ by positivity).trans h.1
  rw [Nat.floor_eq_iff (by positivity)]
  push_cast
  exact ⟨(le_inv_comm₀ (by positivity) p).mpr h.2,by
    have e := (inv_lt_comm₀ (by positivity) p).mp h.1
    linarith⟩

private lemma strips : (⋃ n, strip n) = Ioc (0:ℝ) 1 := by
  ext x
  constructor
  · intro g
    obtain ⟨n,h⟩ := mem_iUnion.mp g
    exact ⟨(show 0 < ((n:ℝ)+2)⁻¹ by positivity).trans h.1,h.2.trans
      (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))⟩
  · rintro ⟨p,t⟩
    have l : 1 ≤ ⌊x⁻¹⌋₊ := (Nat.one_le_floor_iff _).mpr (one_le_inv₀ p |>.mpr t)
    obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt l)
    have b := Nat.floor_le (inv_pos.mpr p).le
    have c := Nat.lt_floor_add_one x⁻¹
    rw [e] at b c
    push_cast at b c
    exact mem_iUnion.mpr ⟨n,(inv_lt_comm₀ (by positivity) p).mpr (by linarith),
      (le_inv_comm₀ p (by positivity)).mpr b⟩

private lemma distinct : Pairwise (fun n m ↦ Disjoint (strip n) (strip m)) := by
  intro n m e
  exact disjoint_left.mpr fun _ a b ↦ e (Nat.succ.inj ((strip_floor a).symm.trans (strip_floor b)))

variable {d : ℕ → ℕ} {S : ℝ}

private lemma on_strip (d : ℕ → ℕ) (n : ℕ) :
    EqOn (height (numerator d)) (fun _ ↦ ((n:ℝ)+1)*(n+2)*jump d n) (strip n) := by
  intro x hx
  rw [height,strip_floor hx,numerator,Nat.add_sub_cancel,jump]
  push_cast
  ring

private lemma piece (d : ℕ → ℕ) (n : ℕ) :
    (∫ x in strip n, height (numerator d) x) = jump d n := by
  rw [setIntegral_congr_fun (show MeasurableSet (strip n) from measurableSet_Ioc) (on_strip d n),setIntegral_const,
    strip,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr
      (inv_anti₀ (by positivity) (by linarith))),smul_eq_mul]
  field_simp
  ring

public theorem integral (s : HasSum (jump d) S) :
    IntegrableOn (height (numerator d)) (Ioc (0:ℝ) 1) ∧ quadrature (numerator d) = S := by
  have k : IntegrableOn (height (numerator d)) (⋃ n, strip n) := by
    apply integrableOn_iUnion_of_summable_integral_norm
    · intro n
      rw [integrableOn_congr_fun (on_strip d n) measurableSet_Ioc]
      exact integrableOn_const (by simp [strip])
    · have v (x : ℝ) : ‖height (numerator d) x‖ = height (numerator d) x :=
        Real.norm_of_nonneg (by unfold height; positivity)
      simp only [v,piece]
      exact s.summable
  have h := hasSum_integral_iUnion (s := strip) (fun _ ↦ measurableSet_Ioc) distinct k
  simp only [strips,piece] at h
  rw [strips] at k
  exact ⟨k,h.unique s⟩

@[expose] public def innerDigits := numerator gainInside
@[expose] public def outerDigits := numerator gainOutside

@[expose] public noncomputable def inside_term : Term innerDigits := gain_inside.numerator_of
@[expose] public noncomputable def outside_term : Term outerDigits := gain_outside.numerator_of

public theorem attracting_integral : volume.real attracting = quadrature innerDigits :=
  (integral inside_sum).2.symm

public theorem unweighted_integral :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = -2 * (quadrature innerDigits : ℂ) := by
  have e := moment_zero
  simp only [moment,pow_zero,one_mul,attracting_integral] at e
  exact e

public theorem area_integral : volume.real M = 36 - quadrature outerDigits := by
  rw [outerDigits,(integral outside_sum).2,sub_sub_cancel]

public theorem gap_integral :
    volume.real exceptional = 36 - quadrature outerDigits - quadrature innerDigits := by
  rw [← area_integral,← attracting_integral,attracting,← Grid.sum_area,period_sum.tsum_eq,
    sub_sub_cancel]

end
end MandelbrotArea.ArithmeticTerm

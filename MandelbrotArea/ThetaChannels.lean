module

public import MandelbrotArea.ThetaGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The four component sequences of the area polynomial

They use only counts from the two certified grids and integer
bounds for pi. No area or value of a limit enters the construction
of the polynomial.
-/

open Function Filter
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta
noncomputable section


open ArithmeticTerm PureZeta MeasureTheory Periods

@[expose] public def evenInput (k b : ℕ) :=
  reduce (fun n ↦ k * countOut n + 4 * countIn n + countF n) b

@[expose] public def even_rows (k b : ℕ) : MapsRows (evenInput k b) :=
  subtract_map (fun x ↦ ((multiply_map programOut k x).add
    (multiply_map programIn 4 x)).add (programF x)) b

@[expose] public def evenTarget (k : ℕ) :=
  16 - k * volume.real M + 4 * volume.real attracting + F 1

public lemma even_pos {k : ℕ} (h : k ≤ 6) : 1 < evenTarget k := by
  have t : (k:ℝ) ≤ 6 := by exact_mod_cast h
  unfold evenTarget
  linarith [mul_le_mul_of_nonneg_right t (measureReal_nonneg (μ:=volume) (s:=M)),
    area_lt,in_lower,F_lower]

public lemma even_below {k b : ℕ} (h : k ≤ 6) (v : k*36 = b+16) :
    Below (evenInput k b) (evenTarget k) := by
  have a := ((certified_out.times k).add (certified_in.times 4)).add certified_F
  have e : (k:ℝ)*36 = b+16 := by exact_mod_cast v
  have y : k*(36-volume.real M) + (4:ℕ)*volume.real attracting + F 1 =
      b + evenTarget k := by
    unfold evenTarget
    push_cast
    linarith
  rw [y] at a
  have t := a.subtract b (by linarith [even_pos h])
  rwa [add_sub_cancel_left] at t

@[expose] public def grids : Fin 4 → ℕ → ℕ :=
  ![evenInput 2 56,oddInput,evenInput 6 200,fun n ↦ oddInput n + 8 * countIn n]

@[expose] public def values : Fin 4 → ℝ :=
  ![evenTarget 2,16 - 4*volume.real M - F 1,evenTarget 6,
    16 - 4*volume.real M - F 1 + 8 * volume.real attracting]

@[expose] public def programs : ∀ j, MapsRows (grids j) := by
  refine Fin.cases (even_rows 2 56) ?_
  refine Fin.cases odd_rows ?_
  refine Fin.cases (even_rows 6 200) ?_
  refine Fin.cases ?_ (fun i ↦ Fin.elim0 i)
  exact fun x ↦ (odd_rows x).add (multiply_map programIn 8 x)

public theorem certificates (j : Fin 4) : Below (grids j) (values j) := by
  fin_cases j
  · exact even_below (k:=2) (b:=56) (by decide) (by decide)
  · exact odd_below
  · exact even_below (k:=6) (b:=200) (by decide) (by decide)
  · have h := odd_below.add (certified_in.times 8)
    push_cast at h
    exact h

public theorem floors (j : Fin 4) : 1 < values j := by
  fin_cases j
  · exact even_pos (k:=2) (by decide)
  · exact combined_positive
  · exact even_pos (k:=6) (by decide)
  · change 1 < 16 - 4*volume.real M - F 1 + 8 * volume.real attracting
    linarith [combined_positive,in_lower]

/-- A single polynomial, specified by the four arithmetic programs. -/
@[expose] public def P := assemble programs

public theorem quintic : P.totalDegree ≤ 5 ∧ ∀ x, 0 < PolynomialGrid.evalZ P x :=
  ⟨degree _,positive _⟩

public theorem channels {w : ℂ} (h : w^4 = 1) :
    HasSum (term P (w/4))
      (∑ j : Fin 4, (values j:ℂ)*(w^j.val/4)) :=
  assembled certificates floors programs h

end
end MandelbrotArea.LatticeTheta

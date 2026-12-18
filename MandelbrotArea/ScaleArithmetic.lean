module

public import MandelbrotArea.ScaledGrid
public import MandelbrotArea.PureSeries
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Compiling the normalization with finite arithmetic

All counts and both enclosures of pi use addition, truncated
subtraction, multiplication, Euclidean division, powers and bitwise
operations. The resulting polynomial has only integer coefficients.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.PureZeta
noncomputable section

open ArithmeticTerm
variable {f g : ℕ → ℕ} {S T : ℝ}

open PositiveZeta (Z OnLattice)

@[expose] public def lower_map : MapsRows lowerPi := by
  intro L x X
  unfold lowerPi
  apply X.sum
  intro D k p
  have i := Pack.columns k p X.len
  let C := Pack.const i.len
  have a := (C 4).mul i
  exact ((C 8).mul ((X.duplicate k p).pow 4)).div ((a.add (C 1)).mul (a.add (C 3)))

@[expose] public def upper_map : MapsRows upperPi := by
  intro L x X
  let C := Pack.const X.len
  exact ((lower_map X).add X).add
    ((((C 4).mul (X.pow 4)).div (((C 4).mul X).add (C 1))).add (C 1))

@[expose] public def multiply_map (h : MapsRows f) (k : ℕ) :
    MapsRows (fun n ↦ k*f n) :=
  fun X ↦ (Pack.const X.len k).mul (h X)

@[expose] public def subtract_map (h : MapsRows f) (k : ℕ) :
    MapsRows (reduce f k) :=
  fun X ↦ (h X).sub ((Pack.const X.len k).mul (X.pow 4))

@[expose] public def divide_map (h : MapsRows f) : MapsRows (byPi f) :=
  fun X ↦ ((h X).mul (X.pow 4)).div (upper_map X)

@[expose] public def rescaled (f : ℕ → ℕ) :=
  reduce (byPi (byPi (byPi (byPi (fun n ↦ 16384 * f n))))) 1

@[expose] public def rescale_map (h : MapsRows f) : MapsRows (rescaled f) :=
  subtract_map (divide_map (divide_map (divide_map (divide_map (multiply_map h 16384))))) 1

@[expose] public def table (h : MapsRows f) := Circuit.fromTerm (extra_term (rescale_map h))
@[expose] public def build (h : MapsRows f) := P factorJ (table h)

public theorem Below.transformed (h : Below f S) (k : 1/64 ≤ S) :
    Below (rescaled f) (16384*S/π^4-1) := by
  have e : (16384:ℕ) * S / π / π / π / π = 16384*S/π^4 := by
    push_cast
    ring
  have y : 1 < 16384*S/π^4 := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [pow_lt_pow_left₀ Real.pi_lt_four Real.pi_pos.le (by decide : 4 ≠ 0)]
  rw [← e] at y ⊢
  have z := (h.times 16384).divide.divide.divide.divide.subtract 1 (by simpa)
  rw [Nat.cast_one] at z
  exact z

public theorem Below.series (h : Below f S) (k : 1/64 ≤ S) :
    HasSum (jump (ArithmeticTerm.extra (rescaled f))) (16384*S/π^4-1) :=
  increments (h.transformed k).limit (h.transformed k).bound

public theorem Below.lattice (h : Below f S) (k : 1/64 ≤ S) (w : MapsRows f) :
    OnLattice (build w) :=
  admissible factor_pos (table w) (h.series k).summable

public theorem Below.eval (h : Below f S) (k : 1/64 ≤ S) (w : MapsRows f) :
    Z (build w) 1 = (S:ℂ) :=
  simple (table w) (h.series k)

end
end MandelbrotArea.PureZeta

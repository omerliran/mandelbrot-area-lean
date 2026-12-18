module

public import MandelbrotArea.CubicHorn
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A finite evaluation of the pairings

Each pairing is a sum of two Horn values with explicit prefactors.
The Horn series themselves are absolutely convergent at the arguments
used for the three trace roots.
-/

open Filter Metric Function MeasureTheory Finset MandelbrotArea.Periods MandelbrotArea.Reversion
open scoped Topology Real

namespace MandelbrotArea.Three
noncomputable section

namespace ProductSeries

variable {x y X Y : ℂ} {h g d m : ℕ}

public theorem horn_summable (b : Small x y) (c : Small X Y) (ny : y ≠ 0) (nX : X ≠ 0)
    (t : h+2*d=g+m) :
    Summable (Horn.term (top h g d m) (bottom h d m) (x*X) (y*Y) (y*X^2)) := by
  have a := (cell_summable b c h g).comp_injective (side_injective h d)
  have p : y^d * X^m ≠ 0 := by positivity
  apply (a.mul_left (y^d*X^m)⁻¹).congr
  intro w
  rw [comp_apply,cone_term t,inv_mul_cancel_left₀ p]

@[expose] public def paired (h g : ℕ) (x y X Y : ℂ) : ℂ :=
  value h g g (h+g) x y X Y + value g h (1-g) (2-h-g) X Y x y

public theorem paired_sum (b : Small x y) (c : Small X Y) (a : h ≤ 1) (v : g ≤ 1) :
    HasSum (pair x y X Y h g) (paired h g x y X Y) := by
  have r : h+2*g = g+(h+g) := by omega
  have s : g+2*(1-g) = h+(2-h-g) := by omega
  have e : ∑' n, pair x y X Y h g n = paired h g x y X Y := by
    rw [cone_decomposition b c h g (by omega : g+(1-g)=1),cone_value r,cone_value s,paired]
  exact e ▸ (pair_summable b c h g).hasSum

open scoped ComplexConjugate

public lemma conj_small (b : Small x y) : Small (conj x) (conj y) :=
  ⟨by simpa using b.left,by simpa using b.right⟩

public lemma conj_part (x y : ℂ) (h n : ℕ) :
    conj (part x y h n) = part (conj x) (conj y) h n := by
  unfold part
  split
  · simp [trinomial]
  · simp

@[expose] public def evaluation (x y u v : ℂ) :=
  π * ((u*conj u)*paired 0 0 x y (conj x) (conj y)
    + (u*conj v)*paired 0 1 x y (conj x) (conj y)
    + (v*conj u)*paired 1 0 x y (conj x) (conj y)
    + (v*conj v)*paired 1 1 x y (conj x) (conj y))

public lemma expansion (x y u v : ℂ) (n : ℕ) :
    (↑(π*(n+1:ℝ)*‖cubicCoeff x y u v n‖^2) : ℂ) =
      π*((u*conj u)*pair x y (conj x) (conj y) 0 0 n
        + (u*conj v)*pair x y (conj x) (conj y) 0 1 n
        + (v*conj u)*pair x y (conj x) (conj y) 1 0 n
        + (v*conj v)*pair x y (conj x) (conj y) 1 1 n) := by
  push_cast
  rw [← Complex.mul_conj',cubicCoeff]
  simp only [map_div₀,map_add,map_mul,map_natCast,map_one,conj_part,pair]
  have k : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp
  ring

public theorem evaluation_sum (b : Small x y) (u v : ℂ) :
    HasSum (fun n : ℕ ↦ (↑(π*(n+1:ℝ)*‖cubicCoeff x y u v n‖^2) : ℂ)) (evaluation x y u v) := by
  have c := conj_small b
  have a0 := (paired_sum b c (h := 0) (g := 0) (by decide) (by decide)).mul_left (u*conj u)
  have a1 := (paired_sum b c (h := 0) (g := 1) (by decide) (by decide)).mul_left (u*conj v)
  have b0 := (paired_sum b c (h := 1) (g := 0) (by decide) (by decide)).mul_left (v*conj u)
  have b1 := (paired_sum b c (h := 1) (g := 1) (by decide) (by decide)).mul_left (v*conj v)
  simp_rw [expansion]
  exact (((a0.add a1).add b0).add b1).mul_left (π:ℂ)

end ProductSeries

end
end MandelbrotArea.Three

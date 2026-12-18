module

public import MandelbrotArea.ThirdAreas
public import MandelbrotArea.RepresentationCounts
public import MandelbrotArea.FabryBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Coefficients of the normalized representation series

Grouping the absolutely convergent lattice sum by its positive
heights gives coefficients r(n)/n. Every represented height has
coefficient of modulus at least 1/n.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.CubicTwist
noncomputable section

open OddKernel

open PolynomialGrid PositiveZeta

variable {ι : Type} {q : MvPolynomial ι ℤ} {z : ℂ} {n : ℕ}

@[expose] public def sequence (q : MvPolynomial ι ℤ) (n : ℕ) :=
  reps q n / (n:ℂ)

public lemma discrete (q : MvPolynomial ι ℤ) : Fabry.Discrete (sequence q) := by
  intro n h
  have a : n ≠ 0 := by rintro rfl; simp [sequence] at h
  have p : (fiber q n).ncard ≠ 0 := by
    intro e
    simp [sequence,reps,e] at h
  have b : (1:ℝ) ≤ (fiber q n).ncard := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr p
  rwa [sequence,reps,norm_div,Complex.norm_natCast,Complex.norm_natCast,mul_div_cancel₀ _
    (show (n:ℝ) ≠ 0 by exact_mod_cast a)]

public structure Lattice (q : MvPolynomial ι ℤ) : Prop where
  lower : ∀ x, 1 ≤ evalZ q x
  summable : Summable (coefficient q)

namespace Lattice
variable (h : Lattice q)
include h

public theorem integer (x : ι → ℕ) : (value q x:ℤ) = evalZ q x :=
  Int.toNat_of_nonneg (zero_le_one.trans (h.lower x))

public theorem finite (n : ℕ) : {x | value q x ≤ n}.Finite := by
  have t := h.summable.tendsto_cofinite_zero.eventually_lt_const
    (show (0:ℝ) < 1 / ((n:ℝ)+1) by positivity)
  change {x | coefficient q x < 1 / ((n:ℝ)+1)}ᶜ.Finite at t
  refine t.subset ?_
  intro x hx
  change value q x ≤ n at hx
  change ¬coefficient q x < 1 / ((n:ℝ)+1)
  have l : evalZ q x ≤ (n:ℤ) := (h.integer x) ▸ (by exact_mod_cast hx : (value q x:ℤ) ≤ n)
  exact not_lt.mpr (one_div_le_one_div_of_le
    (by exact_mod_cast (show (0:ℤ) < evalZ q x from h.lower x))
    (le_trans (by exact_mod_cast l : (evalZ q x:ℝ) ≤ n) (le_add_of_nonneg_right zero_le_one)))

public theorem infinite [Nonempty ι] : ∃ᶠ n in atTop, sequence q n ≠ 0 := by
  refine frequently_atTop.mpr fun m ↦ ?_
  obtain ⟨x,v⟩ := (h.finite m).exists_notMem
  have e : m < value q x := not_le.mp v
  have t : (fiber q (value q x)).Finite :=
    (h.finite _).subset fun _ g ↦ (show value q _ = _ from g).le
  have b : 0 < (fiber q (value q x)).ncard := Set.ncard_pos t |>.mpr ⟨x,rfl⟩
  refine ⟨_,e.le,div_ne_zero ?_ ?_⟩
  · unfold reps; exact_mod_cast b.ne'
  · exact_mod_cast (Nat.zero_lt_of_lt e).ne'

public theorem group (w : ‖z‖ ≤ 1) :
    HasSum (fun i ↦ sequence q i * z^i) (phi q z) := by
  refine ((bounded h.summable w).hasSum.tsum_fiberwise (value q)).congr_fun fun i ↦ ?_
  have e (x : fiber q i) : mono q z x = z^i * (1/(i:ℂ)) := by
    have m : value q x = i := x.property
    change z^(value q x) * ((1/(evalZ q x:ℝ):ℝ):ℂ) = _
    rw [← h.integer,m]
    push_cast
    rfl
  change sequence q i * z^i = ∑' x : fiber q i, mono q z x
  simp_rw [e,tsum_const,Nat.card_coe_set_eq,nsmul_eq_mul,sequence,reps]
  ring

public theorem absolute_coeff : Summable (fun j ↦ ‖sequence q j‖) := by
  have m := (h.group (z:=1) (by simp)).summable.norm
  simpa using m

public theorem equality (w : ‖z‖ ≤ 1) : phi q z = Fabry.series (sequence q) z :=
  (h.group w).tsum_eq.symm

end Lattice

end
end MandelbrotArea.CubicTwist

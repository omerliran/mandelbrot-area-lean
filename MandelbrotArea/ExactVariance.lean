module

public import MandelbrotArea.OddTranslation
public import MandelbrotArea.FallingMass
public import MandelbrotArea.LatticeWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Removing the sign by averaging two natural shifts

The independent samples are exchangeable and the second moment
of twice their difference equals one. This accounts for the
constant subtraction in the number of triples with given sum.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.OrdinaryZeta
noncomputable section


public theorem times {α β : Type} {f : α → ℝ} {g : β → ℝ} {a b : ℝ}
    (s : HasSum f a) (t : HasSum g b) :
    HasSum (fun x : α × β ↦ f x.1 * g x.2) (a*b) :=
  s.mul t (summable_mul_of_summable_norm s.summable.norm t.summable.norm)

@[expose] public def prob (u : ℕ × ℕ) := mass u.1 * mass u.2
@[expose] public def gap (u : ℕ × ℕ) : ℤ := u.1 - (u.2:ℤ)

public lemma prob_pos (u : ℕ × ℕ) : 0 < prob u := mul_pos (mass_pos _) (mass_pos _)

public lemma prob_sum : HasSum prob (normal^2) := (sq normal).symm ▸ times total total

public theorem variance :
    HasSum (fun u ↦ (2*(gap u:ℝ))^2 * prob u) (normal^2) := by
  have s := (((times second total).add (times total second)).sub
    ((times mean mean).mul_left 2)).mul_left 4
  convert s using 1
  · ext u
    unfold prob gap
    push_cast
    ring
  · ring

@[expose] public def pairedSum (t L : ℤ) :=
  normal^2 * (basic t + (4*(t:ℝ)^2 + (L:ℝ)^2 - 1) * sqMass t)

@[expose] public def summand (t L : ℤ) (p : (ℕ × ℕ) × ℕ) :=
  prob p.1 * shifted t (L * gap p.1) p.2

public lemma summand_nonneg (t L : ℤ) (p : (ℕ × ℕ) × ℕ) : 0 ≤ summand t L p :=
  mul_nonneg (prob_pos _).le (shifted_nonneg _ _ _)

private def flip : ((ℕ × ℕ) × ℕ) ≃ ((ℕ × ℕ) × ℕ) :=
  Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)

private lemma swap (t L : ℤ) (u : ℕ × ℕ) (n : ℕ) :
    summand t L (flip (u,n)) = prob u * shifted t (-(L * gap u)) n := by
  change mass u.2 * mass u.1 * shifted t (L * ((u.2:ℤ) - u.1)) n = _
  rw [mul_comm (mass u.2),← mul_neg,gap,neg_sub]
  rfl

public theorem average (t L : ℤ) : HasSum (summand t L) (pairedSum t L) := by
  let f := summand t L
  let g u := prob u * (2 * (basic t + (4*(t:ℝ)^2 + 4*((L*gap u:ℤ):ℝ)^2 - 1) * sqMass t))
  have b : HasSum g (2*pairedSum t L) := by
    have s := ((prob_sum.mul_left (basic t + (4*(t:ℝ)^2-1)*sqMass t)).add
      (variance.mul_left ((L:ℝ)^2*sqMass t))).mul_left 2
    convert s using 1
    · ext u
      unfold g
      push_cast
      ring
    · unfold pairedSum
      ring
  have a : HasSum (fun p ↦ f p + f (flip p)) (2*pairedSum t L) := by
    refine PolynomialGrid.nonneg_product (fun _ ↦ add_nonneg (summand_nonneg _ _ _)
      (summand_nonneg _ _ _)) ?_ b
    intro u
    refine ((translate t (L*gap u)).mul_left (prob u)).congr_fun ?_
    intro k
    unfold f
    rw [swap,mul_add]
    rfl
  have s : Summable f := a.summable.of_nonneg_of_le (summand_nonneg _ _)
    (fun _ ↦ le_add_of_nonneg_right (summand_nonneg _ _ _))
  have e := a.unique (s.hasSum.add (flip.hasSum_iff.mpr s.hasSum))
  exact s.hasSum_iff.mpr (by linarith)

end
end MandelbrotArea.OrdinaryZeta

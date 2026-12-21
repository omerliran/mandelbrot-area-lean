module

public import MandelbrotArea.BackwardSparse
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
# A lower bound on the inverse radius from the number of close critical images
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l q : ℕ} {R r d a b s : ℝ}

@[expose] public def posts (c : ℂ) (r : ℝ) (n : ℕ) :=
  (Finset.range n).filter (fun i ↦ ‖critical i c‖ < 2*r)

public lemma mem_posts : i ∈ posts c r n ↔ i < n ∧ ‖critical i c‖ < 2*r := by
  simp [posts]

public lemma posts_card (c : ℂ) (r : ℝ) (n : ℕ) :
    (posts c r (n+1)).card = (posts c r n).card +
      if ‖critical n c‖ < 2*r then 1 else 0 := by
  have b : n ∉ posts c r n := by simp [mem_posts]
  rw [posts,Finset.range_add_one,Finset.filter_insert]
  split
  · exact Finset.card_insert_of_notMem b
  rfl

public theorem post_inverse_of_untrapped (h : Clear c z n r) (a : 0 < r)
    (t : ‖(quad c)^[n] z‖ ≤ r) (s : ∀ i < n, Untrapped c r i) :
    Inverse c ((quad c)^[n] z) z n (r/32^(posts c r n).card) := by
  let w := (quad c)^[n] z
  have b (i : ℕ) (p : i ≤ n) : Tail c w z n i (r/32^(posts c r i).card) := by
    induction i with
    | zero =>
      simpa [posts,Tail,w] using (trivial_inverse (c := c) w a)
    | succ i ih =>
      have k := ih (by omega)
      have l : r/32^(posts c r i).card ≤ r :=
        div_le_self a.le (one_le_pow₀ (by norm_num))
      rw [posts_card]
      split
      · rw [pow_succ,div_mul_eq_div_div,show (r/32^(posts c r i).card)/32 =
          r/32^(posts c r i).card*(1/32) by ring]
        exact k.single_of_untrapped p l t (s i p) h
      · rename_i e
        rw [Nat.add_zero]
        refine k.next (Nat.le_succ i) p ?_
        intro j v u
        have f : j = i := by omega
        subst j
        have d := dist_triangle (critical i c) w 0
        rw [dist_zero_right,dist_zero_right] at d
        change ‖w‖ ≤ r at t
        linarith only [e,t,d,l]
  simpa [Tail] using b n le_rfl

public theorem post_inverse (h : Clear c z n r) (a : 0 < r)
    (t : ‖(quad c)^[n] z‖ ≤ r) (s : NoShort c n) :
    Inverse c ((quad c)^[n] z) z n (r/32^(posts c r n).card) := by
  exact post_inverse_of_untrapped h a t (fun i l ↦ untrapped (s _ l) a)

public theorem post_derivative (h : Clear c z n r) (a : 0 < r) (l : 0 < n)
    (t : ‖(quad c)^[n] z‖ ≤ r) (s : NoShort c n) :
    r ≤ 4*32^(posts c r n).card*‖z‖*‖mulAt c z n‖ := by
  have y := (post_inverse h a t s).slope l
  rw [div_le_iff₀ (by positivity)] at y
  convert y using 1
  ring

end
end MandelbrotArea.Periods.Backward

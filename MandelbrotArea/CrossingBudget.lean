module

public import MandelbrotArea.DisjointCrossings
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Averaging over the annuli

Each slow crossing costs more than twice the average number of
available steps per annulus. At least half the crossings are quick.
Packing the quick crossings gives an upper bound independent of depth.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Separation
noncomputable section


variable {ι : Type} {A B D S K U V : Set ℂ} {p b x y z c : ℂ}
variable {f g : ℂ → ℂ} {r R ε : ℝ} {a d e : ℂ × ℂ}


variable {L N n i j k m : ℕ} {w : ℕ → ℂ}

open Julia Expansion

variable {M : ℕ} {F : ι → ℕ → ℂ}

public lemma average [Fintype ι] (t : ι → ℕ) (e :
    (Finset.univ.filter (fun i ↦ t i ≤ L)).card ≤ M) :
    Fintype.card ι * L ≤ M*L + ∑ i, t i := by
  have m (i) : L ≤ (if t i ≤ L then L else 0) + t i := by
    split <;> omega
  have j := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ m i)
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,smul_eq_mul] at j
  exact j.trans (Nat.add_le_add_right (Nat.mul_le_mul_right L e) _)

public theorem total [Fintype ι] (t : ι → ℕ → ℕ) (h : 0 < N) (p : 0 < L)
    (b : ∀ i, ∑ k ∈ Finset.range N, t i k ≤ N*L)
    (q : ∀ k < N, (Finset.univ.filter (fun i ↦ t i k ≤ 2*L)).card ≤ M) :
    Fintype.card ι ≤ 2*M := by
  have a := Finset.sum_le_sum (s:=Finset.range N) (fun k j ↦
    average (fun i ↦ t i k) (q k (Finset.mem_range.mp j)))
  rw [Finset.sum_const,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    smul_eq_mul,smul_eq_mul,Finset.sum_comm] at a
  have l := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ b i)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at l
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos h p)
  linarith

public theorem budget [Fintype ι] (h : ∀ i, Track c p R N n (F i))
    (t : ball p R \ body c ⊆ D) (j : ∀ i, F i 0 ∈ D)
    (u : Distinct D (fun i ↦ F i 0)) (l : 0 < N) (b : 0 < L) (a : 0 < R)
    (y : n ≤ N*L) : Fintype.card ι ≤ 2*(8*(2*L))^2 :=
  total (fun i ↦ (h i).count) l b (fun i ↦ (h i).cost.trans y)
    (fun _ m ↦ quick h t j u m (by positivity) a)

end
end MandelbrotArea.Periods.Renorm.Separation

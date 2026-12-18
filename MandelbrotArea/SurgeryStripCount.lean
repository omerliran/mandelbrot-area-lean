module

public import MandelbrotArea.SurgeryStripSigned
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Counting centers in an arbitrarily thin neighborhood of the nearest circle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Strip

open Visits
open scoped Classical
open Crowd Circuit
open Expansion

variable {H G : ↑components} {D d α β T u h₀ : ℝ}


@[expose] public def weight (c : ℂ) (n : ℕ) (R : ℝ) :=
  ∑ G ∈ Circuit.near c n R, times n G

public lemma single (h : G ∈ Circuit.near c n R) : times n G ≤ weight c n R :=
  Finset.single_le_sum (f:=times n) (fun V _ ↦ times_nonneg _ V) h

public lemma local_data (s : c ∉ attracting) (h : Cluster.Nearest c n H)
    (u : dist c (central H).val ≤ R) : Local c n R (weight c n R) :=
  ⟨s,(center_dist_pos s H).trans_le u,(times_one h.1).trans
    (single (Circuit.mem_near.mpr ⟨h.1,u⟩)),fun _ e ↦ single e⟩

public lemma mass_le (s : c ∉ attracting) (h : Cluster.Nearest c n H)
    (r : 0 < R) (v : R ≤ 2*dist c (central H).val) :
    mass c n R ≤ 2*weight c n R := by
  rw [weight,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro G e
  have d := h.2 G (Circuit.mem_near.mp e).1
  have y : R/dist c (central G).val ≤ 2 := (div_le_iff₀ (center_dist_pos s G)).mpr
    (by linarith only [d,v])
  rw [Crowd.charge,mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (times_nonneg _ _)
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only [y])

public lemma row (s : c ∉ attracting) (p : dist c (central H).val ≤ R) :
    Layer.sum c n H (Circuit.near c n R) ≤ mass c n R := by
  unfold Layer.sum mass total
  have r := (center_dist_pos s H).trans_le p
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset H _)
    (fun G _ _ ↦ charge_nonneg c n r.le G))
  apply Finset.sum_le_sum
  intro G _
  refine (Layer.term_le s n H G).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (add_le_add_right
    (div_le_div_of_nonneg_right p dist_nonneg) _)) (times_nonneg _ _)

public lemma reduce (a : 1 ≤ T) (l : 0 ≤ B) (j : 1 ≤ A) (q : b ≤ B)
    (m : r ≤ 2*A) (f : t ≤ r) :
    b + 8*T*(1+B+r+2*10^25*T*A) + t ≤ 10^27*T^2*(1+B+A) := by
  have p := one_pos.trans_le a
  have y : 1+B+r+2*10^25*T*A ≤ 3*10^25*T*(1+B+A) := by
    have g := zero_le_one.trans j
    linarith only [m,l,j,a,le_mul_of_one_le_left l a,le_mul_of_one_le_left g a]
  have e : 1+B+A ≤ T^2*(1+B+A) :=
    le_mul_of_one_le_left (by linarith only [j,l]) (one_le_pow₀ a)
  linarith only [mul_le_mul_of_nonneg_left y p.le,e,l,j,q,m,f]

end Strip

end
end MandelbrotArea.Periods.Surgery

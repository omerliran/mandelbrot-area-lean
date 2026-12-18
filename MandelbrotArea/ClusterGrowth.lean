module

public import MandelbrotArea.ClusterRemoval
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
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Growth of the factors in a disk avoiding the centers at its base scale

The factor for a component meeting the disk costs the modulus of the
multiplier to its full multiplicity. This cancels the corresponding
power from the cubic estimate.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

namespace Cluster

variable {G : ↑components} {I W : Finset (↑components)}


@[expose] public def Outer (c : ℂ) (r : ℝ) (I : Finset (↑components)) :=
  ∀ G ∈ I, r ≤ dist c (central G).val

public lemma piece_norm (c x : ℂ) (n : ℕ) (G : ↑components) :
    ‖piece c n G x‖ = (dist x (central G).val / dist c (central G).val)^(n/period G) := by
  rw [piece,norm_pow,norm_div,← dist_eq_norm,← dist_eq_norm]

public lemma ratio (s : c ∉ attracting) (u : r ≤ dist c (central G).val) (p : 1 ≤ L)
    (v : dist x c ≤ L*r) : dist x (central G).val / dist c (central G).val ≤ 2*L := by
  have a := center_dist_pos s G
  rw [div_le_iff₀ a]
  refine (dist_triangle _ c _).trans ?_
  linarith only [v,mul_le_mul_of_nonneg_left u (zero_le_one.trans p),
    mul_le_mul_of_nonneg_right p a.le]

public lemma Outer.growth (u : Outer c r I) (s : c ∉ attracting) (p : 1 ≤ L)
    (v : dist x c ≤ L*r) (i : ℕ) :
    ‖block c i I x‖ ≤ (2*L)^mass i I := by
  rw [block,norm_prod,mass,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
  intro G b
  rw [piece_norm]
  exact pow_le_pow_left₀ (by positivity) (ratio s (u G b) p v) _

public lemma piece_inside (s : c ∉ attracting) (u : r ≤ dist c (central G).val)
    (p : 1 ≤ L) (v : dist x c ≤ L*r) (e : Dirichlet.g G z = x) (i : ℕ) :
    ‖piece c i G x‖ ≤ (16*L)^(i/period G) * ‖z‖^(i/period G) := by
  have a := center_dist_pos s G
  rw [piece_norm,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rcases le_or_gt ‖z‖ (1/2) with h|h
  · rw [div_le_iff₀ a,← e]
    apply (disk_increment s G h).trans
    linarith only [mul_le_mul_of_nonneg_right p (mul_nonneg a.le (norm_nonneg z))]
  apply (ratio s u p v).trans
  linarith only [mul_le_mul_of_nonneg_left h.le (zero_le_one.trans p),p]

public lemma Outer.inside (u : Outer c r I) (s : c ∉ attracting) (p : 1 ≤ L)
    (v : dist x c ≤ L*r) (b : G ∈ I) (e : Dirichlet.g G z = x) (i : ℕ) :
    ‖block c i I x‖ ≤ (16*L)^mass i I * ‖z‖^(i/period G) := by
  classical
  have w : Outer c r (I.erase G) := fun H t ↦ u H (Finset.erase_subset G I t)
  have l := zero_le_one.trans p
  have h := (w.growth s p v i).trans
    (pow_le_pow_left₀ (by positivity) (show 2*L ≤ 16*L by linarith) _)
  have a := piece_inside s (u G b) p v e i
  rw [block,← Finset.mul_prod_erase I _ b,norm_mul,mass,← Finset.add_sum_erase I _ b,pow_add]
  exact (mul_le_mul a h (norm_nonneg _) (by positivity)).trans_eq (by unfold mass; ring)

public lemma mass_mono (I : Finset (↑components)) (v : i ≤ n) : mass i I ≤ mass n I :=
  Finset.sum_le_sum fun _ _ ↦ Nat.div_le_div_right v

public lemma mass_one (b : H ∈ I) (n : ℕ) : n/period H ≤ mass n I :=
  Finset.single_le_sum (f:=fun G ↦ n/period G) (fun _ _ ↦ Nat.zero_le _) b

end Cluster

end
end MandelbrotArea.Periods.Renorm.Visits

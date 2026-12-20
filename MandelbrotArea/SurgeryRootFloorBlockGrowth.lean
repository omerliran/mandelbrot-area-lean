module

public import MandelbrotArea.SurgeryRootFloorBlockChoice
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# An absolute growth bound for every fixed delay
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open Renorm.Envelope Renorm.Expansion Renorm.Julia
variable {η θ ε T S K : ℝ} {q h l : ℕ} {I : Finset ℕ}

variable {u b : ℕ → ℂ}

variable {Z : ℕ → ℂ} {t : ℤ}

variable {U W V : ℤ → ℂ} {G : ℤ → Set ℂ}

variable {α β γ : ℝ} {J : Finset ℤ}

variable {N : ℕ → ℕ}

/-- The constant is independent of m. Only the onset of the
inequality can depend on m. -/
@[expose] public def LaterGrowth (c : ℂ) (m : ℕ) (B : ℝ) :=
  ∀ᶠ n : ℕ in atTop, weights c (n+m) ≤ B*weights c n

public lemma block_choice (s : InfiniteReturns c) (p : 27/4 < B)
    (f : ∀ D : ℝ, 27/4 < D → LaterGrowth c m D) :
    ∀ᶠ n : ℕ in atTop, BlockChoice c n m B := by
  have a (x : ℂ) (_ : x ∈ orbitSet c) :
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop, dist (critical (n+1) c) x ≤ r →
        BlockChoice c n m B := by
    by_cases h : Light c x
    · obtain ⟨D,l,b⟩ := exists_between p
      have t : 0 < D := by linarith only [l]
      obtain ⟨r,w,g⟩ := light_step h ((one_lt_div t).mpr b)
      refine ⟨r,w,?_⟩
      filter_upwards [g,(tendsto_add_atTop_nat 1).eventually (f _ l)] with n v z u
      left
      refine z.trans ((mul_le_mul_of_nonneg_left (v u) t.le).trans_eq ?_)
      field_simp
    exact heavy_choice s h p _
  choose! r u b using a
  obtain ⟨F,S,T⟩ := (orbitSet_compact s).elim_nhds_subcover (fun x ↦ ball x (r x))
    (fun x l ↦ ball_mem_nhds _ (u x l))
  filter_upwards [(Finset.eventually_all F).mpr (fun y l ↦ b y (S y l))] with n v
  obtain ⟨x,h⟩ := mem_iUnion.mp (T (critical_in_orbit c (n+1)))
  obtain ⟨l,e⟩ := mem_iUnion.mp h
  exact v _ l (mem_ball.mp e).le

/-- Every earlier copy can be paid for using the very same bound
one seeks at the later cutoff. The additive constant does not grow. -/
public lemma block_induction (p : 1 ≤ B)
    (f : ∀ᶠ n : ℕ in atTop, BlockChoice c n m B) :
    ∃ C : ℝ, ∀ n : ℕ, weights c (n+1+m) ≤ B*weights c n+C := by
  obtain ⟨N,q⟩ := eventually_atTop.1 f
  let C := weights c (N+1+m)
  refine ⟨C,?_⟩
  have e : 0 ≤ B := zero_le_one.trans p
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n N with g|g
    · exact (weights_mono c (show n+1+m ≤ N+1+m by omega)).trans
        (le_add_of_nonneg_left (mul_nonneg e (weights_pos _ _).le))
    rcases q n g with w|⟨j,l,a⟩
    · exact w.trans (le_add_of_nonneg_right (weights_pos _ _).le)
    have z := ih j (by omega)
    have y := mul_le_mul_of_nonneg_left (weights_mono c l) (sub_nonneg.mpr p)
    rw [block_split] at y z ⊢
    linarith only [a,z,y]

public theorem later_growth (s : InfiniteReturns c) (m : ℕ) :
    ∀ B : ℝ, 27/4 < B → LaterGrowth c m B := by
  induction m with
  | zero =>
    exact fun B p ↦ Eventually.of_forall fun n ↦
      le_mul_of_one_le_left (weights_pos c n).le (by linarith only [p])
  | succ m ih =>
    intro B p
    obtain ⟨D,l,b⟩ := exists_between p
    obtain ⟨C,f⟩ := block_induction (by linarith only [l]) (block_choice s l ih)
    have t := sub_pos.mpr b
    filter_upwards [(divergent s).eventually (eventually_ge_atTop (C/(B-D)))] with n v
    rw [show n+m.succ = n+1+m by omega]
    linarith only [f n,(div_le_iff₀ t).mp v]

end
end MandelbrotArea.Periods.Surgery.RootFloor

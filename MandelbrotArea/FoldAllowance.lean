module

public import MandelbrotArea.ExceptionalPhases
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
# Spacing when both tests fail at a bounded number of stages
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Folds
variable {V : Set ℂ} {J : Finset ℕ} {φ ψ : ℂ → ℂ}

open Preimages

@[expose] public def Defect (a : ℂ) (n i : ℕ) (L : ℝ) (m : ℕ) : Prop :=
  i+1 < n ∧ ¬Target a n i L ∧ ¬Sparse a i (2*‖critical i a‖) m

@[expose] public def Allowance (a : ℂ) (n : ℕ) (L : ℝ) (m k : ℕ) : Prop :=
  ∀ J : Finset ℕ, (∀ i ∈ J, Defect a n i L m) → J.card ≤ k

@[expose] public def scaleCost (L : ℝ) (m k : ℕ) := 128 * (96:ℝ)^k * factorCost L m

public lemma scale_one (l : 0 ≤ L) (m k : ℕ) : 1 ≤ scaleCost L m k := by
  unfold scaleCost
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))) (cost_one l m)

public theorem Allowance.inject (l : 0 ≤ L) (h : Nearest a n r) (s : Allowance a n L m k) :
    InjOn ((quad a)^[n]) (ball a (r/scaleCost L m k)) := by
  let R := r/factorCost L m
  have b := cost_one l m
  have p := div_pos h.positive (one_pos.trans_le b)
  have e : R ≤ r := div_le_self h.positive.le b
  have d : ∀ j < n-1, Small a j (R/96^k) := by
    apply amortize p
    · intro j t x w u
      exact (mem_ball.mp (ball_subset_ball e w)).not_ge (h.minimum _ ⟨j,by omega,u⟩)
    intro J t
    apply s
    intro j v
    obtain ⟨u,z⟩ := t j v
    have q : j+1 < n := by omega
    exact ⟨q,fun g ↦ z (fun _ w ↦ regular_estimate l h (.inl g) q w),
      fun g ↦ z (fun _ w ↦ regular_estimate l h (.inr g) q w)⟩
  have w : r/scaleCost L m k = R/96^k/(4*32) := by
    unfold R scaleCost
    rw [div_div,div_div]
    congr 1
    ring
  rw [w]
  apply inject_of_moduli (div_pos p (by positivity)) (by norm_num)
  · intro i t
    rw [← critical_eq]
    exact h.first.earlier i t
  intro i t z u
  exact h.extend_moduli t
    (ball_subset_ball ((div_le_self p.le (one_le_pow₀ (by norm_num))).trans e) u)
    (fun j v ↦ d j (by omega) z u)

public theorem Allowance.spacing (l : 0 ≤ L) (h : Nearest a n r) (s : Allowance a n L m k) :
    Spaced a n (scaleCost L m k) := by
  intro z b e
  obtain ⟨y,w,d⟩ := h.attains
  refine ⟨y,w,?_⟩
  rw [d,mul_comm,← div_le_iff₀ (one_pos.trans_le (scale_one l m k))]
  have p := div_pos h.positive (one_pos.trans_le (scale_one l m k))
  by_contra! u
  exact e (s.inject l h (mem_ball.mpr u) (mem_ball_self p)
    (b.trans (h.first.hit.symm.trans (critical_eq _ _))))

public theorem Allowance.separation (o : 0 < R) (w : clear a R n) (u : critical n a = 0)
    (z : critical n b = 0) (e : b ≠ a) (l : 0 ≤ L) (s : Allowance a n L m k) :
    R ≤ Preimages.cost (scaleCost L m k)*dist b a := by
  have p : 0 < n := by
    by_contra! d
    rw [Nat.eq_zero_of_le_zero d] at u z
    exact e (z.trans u.symm)
  have a₀ : FirstHit a n := ⟨u,w _ (mem_ball_self o)⟩
  obtain ⟨H,rfl,t⟩ := Sublevel.exact_center a₀
  obtain ⟨r,h⟩ := nearest_exists a₀ p (by
    have y := before H (Dirichlet.center_in H)
    rwa [t,Nat.add_sub_cancel] at y)
  have y := Preimages.compare (H:=H) (b:=b) (B:=scaleCost L m k) o
  rw [t,Nat.add_sub_cancel] at y
  exact y w z e (scale_one l m k) (s.spacing l h)

end Folds

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits

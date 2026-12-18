module

public import MandelbrotArea.PreimageScale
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
The first visit on the scale of the nearest preimage, assuming those preimages form one small cluster.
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
namespace Preimages
variable {h F : ℂ → ℂ} {d M T : ℝ}

@[expose] public def Packed (a : ℂ) (n : ℕ) (r : ℝ) :=
  ∀ x, Earlier a n x → dist x a ≤ 10^10*r →
    ∀ y, Earlier a n y → dist y a ≤ 10^10*r → 1024*dist x y ≤ r

public structure Visit (a : ℂ) (n i : ℕ) (r : ℝ) : Prop extends Nearest a n r where
  packed : Packed a n r
  index : i < n
  close : ‖critical i a‖^2 ≤ 2*r
  far : ∀ k < i, 16000*‖critical i a‖ ≤ ‖critical k a‖

public lemma Nearest.choose (s : Nearest a n r) (b : Packed a n r) (w : j < n)
    (t : ‖critical j a‖^2 ≤ 10^10*r) : ∃ i, Visit a n i r := by
  let p (i) := i < n ∧ ‖critical i a‖^2 ≤ 10^10*r
  have y : ∃ i, p i := ⟨j,w,t⟩
  let i := Nat.find y
  have v : p i := Nat.find_spec y
  obtain ⟨z,k,u⟩ := s.attains
  have e : dist (critical (i+1) a) a = ‖critical i a‖^2 := by rw [dist_comm,return_offset]
  have f := b _ (s.prior v.1) (e.trans_le v.2) _ k (by linarith only [s.positive,u])
  have c : ‖critical i a‖^2 ≤ 2*r := by
    linarith only [dist_triangle (critical (i+1) a) z a,e,f,u,s.positive]
  refine ⟨i,s,b,v.1,c,?_⟩
  intro k l
  have q : 10^10*r < ‖critical k a‖^2 :=
    lt_of_not_ge fun m ↦ Nat.find_min y l ⟨l.trans v.1,m⟩
  nlinarith only [q,c,s.positive,norm_nonneg (critical k a)]

namespace Visit
variable (s : Visit a n i r)
include s

public lemma value : 0 < ‖critical i a‖ := norm_pos_iff.mpr (s.first.earlier i s.index)

public lemma regular : 0 < ‖dyn a i‖ :=
  norm_pos_iff.mpr (dyn_before_return fun _ w ↦ s.first.earlier _ (w.trans s.index))

public lemma depth : Sublevel.Depth a i (16*‖critical i a‖*‖dyn a i‖) := by
  refine ⟨?_,?_,?_⟩
  · have d := first_visit (s.short _ s.index) s.value (fun k l ↦ by
      linarith only [s.value,s.far k l])
    rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two] at d
    linarith only [d]
  · rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two]
    linarith only [mul_pos s.value s.regular]
  intro j l
  linarith only [mul_le_mul_of_nonneg_right (s.far j l) s.regular.le]

public theorem pullback :
    ∃ (ρ : ℝ) (y : ℂ), DeepLanding a i ρ (16*‖critical i a‖) ∧
      y ∈ ball a ρ ∧ (quad a)^[i] y = 0 ∧ r ≤ ρ ∧ ρ ≤ 512*r ∧
      1024 * dist (critical (i+1) a) y ≤ r := by
  let ρ := Sublevel.radius a i (16*‖critical i a‖*‖dyn a i‖)
  have k : DeepLanding a i ρ (16*‖critical i a‖) := by
    have x := s.depth.landing
    rwa [mul_div_cancel_right₀ _ s.regular.ne'] at x
  obtain ⟨y,z,b⟩ := s.depth.root_exists
  have v : Earlier a n y := ⟨i,s.index,b⟩
  have d : dist y a < ρ := mem_ball.mp z
  have w : ρ ≤ 512*r := by
    have u := mul_le_mul_of_nonneg_left s.depth.scale k.radius.le
    rw [mul_comm _ ‖dyn a i‖,← mul_assoc,k.size] at u
    linarith only [u,s.close]
  refine ⟨ρ,y,k,z,b,((s.toNearest.minimum _ v).trans_lt d).le,w,?_⟩
  apply s.packed _ (s.toNearest.prior s.index) _ y v
  · linarith only [d,w,s.positive]
  rw [dist_comm,return_offset]
  linarith only [s.close,s.positive]
end Visit

end Preimages

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits

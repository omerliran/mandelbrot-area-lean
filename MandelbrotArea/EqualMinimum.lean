module

public import MandelbrotArea.EqualLower
public import MandelbrotArea.CoreComparison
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
Lower and upper bounds for the analytic factor left after removing centers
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

open Cluster
variable {G : ↑components} {I : Finset (↑components)} {d : ℝ}

public theorem minimum_exists (q : ℕ) (b : 1 ≤ B) (l : 0 ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c : ℂ} {R r D d : ℝ} {n : ℕ} {I : Finset (↑components)},
      SamePeriod c R n q I → c ∉ attracting → Core c R r D L → Outer c d I →
      r ≤ B*d → (∃ a ∈ closedBall c r, critical n a = 0) →
      ∀ {g : ℂ → ℂ}, (∀ x, AnalyticAt ℂ g x) →
      (∀ x, dyn x (n+1) = Cluster.block c (n+1) I x * g x) →
      ∀ x ∈ ball c r, 1 ≤ K*‖g x‖ := by
  obtain ⟨C,k,v⟩ := few_floor L q
  have p := one_pos.trans_le b
  have y : 0 < allowance C L := lt_of_lt_of_le (by norm_num) (allowance_large k l)
  let K := (2*B)^q * allowance C L
  refine ⟨K,by unfold K; positivity,?_⟩
  rintro c R r D d n I h s u o y' ⟨a,t,j⟩ g f e x m
  apply ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s:={x}ᶜ)
    ((f x).continuousAt.norm.tendsto.const_mul K))
  filter_upwards [block_near s I (n+1) x,mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds m)]
    with z w r'
  have d' := h.divide s u l o b y' k r' w (v u h.few j t (ball_subset_closedBall r'))
  rw [e,norm_mul] at d'
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr w)
  unfold K
  linarith only [d']

public lemma SamePeriod.center (h : SamePeriod c R n q I) (s : c ∉ attracting)
    (o : Outer c d I) (b : 1 ≤ B) (t : H ∈ I) (v : dist c (central H).val ≤ B*d)
    (u : ∀ x, AnalyticAt ℂ g x)
    (e : ∀ x, dyn x (n+1) = Cluster.block c (n+1) I x * g x) :
    dist c (central H).val * jac H ≤ (2*B)^q * ‖g (central H)‖ := by
  classical
  have w := Cluster.remainder (I:=I.erase H) (n:=n+1) s (Finset.notMem_erase H I)
    u (by rwa [Finset.insert_erase t])
  rw [h.same H t,Nat.div_self (Nat.succ_pos _),Nat.mod_self,pow_one,
    show dyn (central H) 0 = 1 from rfl,norm_one,mul_one] at w
  rw [← w]
  exact mul_le_mul_of_nonneg_right
    (h.growth (Finset.erase_subset H I) s o b (by rwa [dist_comm])) (norm_nonneg _)

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits

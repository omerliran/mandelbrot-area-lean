module

public import MandelbrotArea.ContactDeep
public import MandelbrotArea.GeometricPeriod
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
Turning the branch estimate into a finite set of exact-period components.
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

open Cluster

public lemma bunch_of_few (u : clear c (dist c (central H).val) (period H))
    (s : Few c ((1+δ)*dist c (central H).val) (period H-1) q)
    (o : 0 < dist c (central H).val) (w : 0 < δ) :
    Bunch c H δ q := by
  classical
  let d := dist c (central H).val
  let A := ball c ((1+δ)*d)
  let F := fun G : ↑components ↦ (central G).val
  let I := (Collar.block (period H)).filter (fun G ↦ F G ∈ A)
  have a (G : ↑components) : G ∈ I ↔ period G = period H ∧ F G ∈ A := by
    rw [Finset.mem_filter,Collar.mem_block]
  have y (G) (t : G ∈ I) : critical (period H-1) (F G) = 0 := by
    rw [← ((a _).mp t).1]
    exact (central_hit G).hit
  have b := Nat.sub_add_cancel (period_pos H)
  refine ⟨I,(a H).mpr ⟨rfl,?_⟩,?_,?_,?_,?_⟩
  · change dist (central H).val c < (1+δ)*dist c (central H).val
    rw [dist_comm]
    exact lt_mul_of_one_lt_left o (by linarith)
  · intro G t
    by_contra! k
    exact u _ (mem_ball.mpr ((dist_comm _ _).trans_lt k)) _ (by omega : period H-1 < period H)
      (y G t)
  · obtain ⟨J,j,h⟩ := s.level
    have l : I.image F ⊆ J := by
      intro x m
      obtain ⟨G,t,rfl⟩ := Finset.mem_image.mp m
      exact h _ ((a G).mp t).2 (y G t)
    have k : Injective F := fun G H e ↦ by
      by_contra d
      exact central_separate d e
    rw [← Finset.card_image_of_injective I k]
    exact (Finset.card_le_card l).trans j
  · intro G t
    rw [b]
    exact ((a _).mp t).1
  intro G m k
  have y : F G ∈ A := mem_ball.mpr ((dist_comm _ _).trans_lt k)
  refine (a G).mpr ⟨?_,y⟩
  have p := period_pos G
  by_contra l
  exact s.free _ y _ (show period G-1 < period H-1 by omega) (central_hit G).hit

@[expose] public def Gap (c : ℂ) (H : ↑components) (δ : ℝ) : Prop :=
  clear c (dist c (central H).val) (period H) ∧
    clear c ((1+δ)*dist c (central H).val) (period H-1)

@[expose] public def Deep (c : ℂ) (n : ℕ) (K : ℝ) : Prop :=
  ∀ i < n, K * ‖critical n c‖ ≤ ‖critical i c‖

@[expose] public def ratio (δ : ℝ) := (1+δ/2)/min (δ/12) (1/2)

public theorem Gap.core (p : 0 < δ) (o : c ∉ attracting) (w : Gap c H δ) :
    let r := (1+δ/2)*dist c (central H).val
    ∃ R D : ℝ, 0 < D ∧ 0 < r ∧ r+6*D ≤ R ∧ r ≤ D*ratio δ ∧
      clear c R (period H-1) ∧ clear c (2*D) (period H-1+1) := by
  dsimp only
  let ε := min (δ/12) (1/2)
  have v : 0 < ε := by unfold ε; positivity
  let d := dist c (central H).val
  have s : 0 < d := center_dist_pos o H
  refine ⟨(1+δ)*d,ε*d,mul_pos v s,by positivity,?_,?_,w.2,?_⟩
  · have : ε*d ≤ δ/12*d := mul_le_mul_of_nonneg_right (min_le_left _ _) s.le
    unfold d at *
    linarith only [this]
  · change (1+δ/2)*d ≤ ε*d*((1+δ/2)/ε)
    field_simp
    exact le_rfl
  rw [Nat.sub_add_cancel (period_pos H)]
  have : 2*(ε*d) ≤ d := by
    linarith only [mul_le_mul_of_nonneg_right (show ε ≤ 1/2 from min_le_right _ _) s.le]
  exact fun _ t ↦ w.1 _ (ball_subset_ball this t)

public theorem bunch (p : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ q : ℕ, ∀ {c : ℂ} {H : ↑components}, c ∉ attracting →
      Gap c H δ → Deep c (period H-1) K → Bunch c H (δ/2) q := by
  obtain ⟨K,a,q,h⟩ := few (ratio δ)
  refine ⟨K,a,q,?_⟩
  intro c H o w b
  obtain ⟨R,D,v,s,l,k,u,t⟩ := w.core p o
  exact bunch_of_few w.1 (h v s l k u t b) (center_dist_pos o H) (half_pos p)

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits

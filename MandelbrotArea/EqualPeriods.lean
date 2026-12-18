module

public import MandelbrotArea.FewRoute
public import MandelbrotArea.ClusterCutoff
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
A finite group of centers of the same period

Every center through the indicated period in the disk belongs to the
group. This condition translates into a bound on the number of contacts.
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

public structure SamePeriod (c : ℂ) (R : ℝ) (n q : ℕ) (I : Finset (↑components)) : Prop where
  card : I.card ≤ q
  same : ∀ G ∈ I, period G = n+1
  full : ∀ G : ↑components, period G ≤ n+1 → dist c (central G).val < R → G ∈ I

namespace SamePeriod
variable {W : Finset (↑components)}
variable (h : SamePeriod c R n q I)
include h

public lemma contact (m : x ∈ ball c R) (l : i ≤ n) (e : critical i x = 0) :
    i = n ∧ ∃ G ∈ I, (central G).val = x := by
  let a : ↑centers := ⟨x,i,e⟩
  let G := componentOf a
  have t : (central G).val = x :=
    congrArg Subtype.val (center_bijection.1 (central_spec G))
  have v : period G ≤ i+1 := by
    by_contra! y
    exact (central_hit G).earlier i (show i < period G-1 by omega) (by rw [t,e])
  have u := h.full G (v.trans (Nat.succ_le_succ l)) (by rwa [t,dist_comm,← mem_ball])
  have w := h.same _ u
  exact ⟨by omega,G,u,t⟩

public theorem few : Few c R n q := by
  classical
  refine ⟨fun _ m _ l e ↦ l.ne (h.contact m l.le e).1,
    I.image (fun G ↦ (central G).val),Finset.card_image_le.trans h.card,?_⟩
  exact fun _ m e ↦ Finset.mem_image.mpr (h.contact m le_rfl e).2

public lemma mass_le (v : W ⊆ I) : Cluster.mass (n+1) W ≤ q := by
  have y : Cluster.mass (n+1) W = ∑ _G ∈ W, 1 := by
    apply Finset.sum_congr rfl
    intro G u
    rw [h.same _ (v u),Nat.div_self (Nat.succ_pos _)]
  rw [y]
  simpa using (Finset.card_le_card v).trans h.card

public lemma growth (v : W ⊆ I) (s : c ∉ attracting) (o : Outer c d I)
    (l : 1 ≤ L) (t : dist x c ≤ L*d) :
    ‖Cluster.block c (n+1) W x‖ ≤ (2*L)^q := by
  have w : Outer c d W := fun G u ↦ o G (v u)
  exact (w.growth s l t _).trans (pow_le_pow_right₀ (by linarith) (h.mass_le v))

end SamePeriod

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits

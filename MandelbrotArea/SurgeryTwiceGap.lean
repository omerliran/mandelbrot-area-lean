module

public import MandelbrotArea.SurgeryTwiceRecord
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# Local sparsity precludes all derivative records up to twice an early period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Twice

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Blocks Windows Punctures.Contacts
open Ramified.Landing.FullPull

variable {J : ℕ} {Y T : ℝ}

public lemma late (s : c ∉ attracting) (N q : ℕ) :
    ∀ᶠ n in atTop, ∀ (I : Finset ↑components) (R : ℝ), I.card ≤ q → Covers c n R I →
      ∀ G : ↑components, dist c (central G).val < R → N < period G := by
  have t : ∀ᶠ n in atTop, ∀ G ∈ Cluster.cutoff N,
      q < (Circuit.near c n (dist c (central G).val)).card :=
    (Finset.finite_toSet (Cluster.cutoff N)).eventually_all.mpr
      (fun G _ ↦ Crowd.near_card s q G)
  filter_upwards [t] with n d
  intro I R u h G l
  by_contra! v
  apply (d G (Cluster.mem_cutoff.mpr v)).not_ge
  refine (Finset.card_le_card (show _ ⊆ I from ?_)).trans u
  intro F g
  obtain ⟨a,b⟩ := Circuit.mem_near.mp g
  exact h F a (b.trans_lt l)

public theorem gap (s : c ∉ attracting) (w : ¬Ample c) (a : 0 < A)
    (p : 0 < δ) (v : δ ≤ 1) (q : ℕ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ᶠ n in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
      ∀ I : Finset ↑components, I.card ≤ q → Covers c n ((1+δ)*dist c (central H).val) I →
      ∃ G : ↑components, period G ≤ n ∧
        (1+η)*dist c (central G).val ≤ (1+δ)*dist c (central H).val ∧ Choice c n G η q ∧
        ∀ i, period G ≤ i → i ≤ 2*period G → i ≤ n → ¬Low c A i := by
  obtain ⟨η,e,t,k⟩ := Windows.gain p q
  obtain ⟨N,f⟩ := eventually_atTop.1 (obstruction s w a e q)
  refine ⟨η,e,t,?_⟩
  filter_upwards [late s N q] with n L
  intro H h I u b
  obtain ⟨G,l,x,r⟩ := choose s e t v k h I u b
  have d := L I _ u b G ((lt_mul_of_one_lt_left (center_dist_pos s G)
    (by linarith only [e])).trans_le x)
  refine ⟨G,l,x,r,?_⟩
  intro i j m y z
  exact f _ d.le G _ rfl (by rwa [Nat.add_sub_of_le j]) (r.window j m y)

end Twice

end
end MandelbrotArea.Periods.Surgery

module

public import MandelbrotArea.SurgeryTwiceGap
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
# Counting centers all the way to a doubled period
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

public theorem old (s : c ∉ attracting) (w : ¬Ample c) (a : 0 < A)
    (p : 0 < δ) (v : δ ≤ 1) (q : ℕ) :
    ∀ᶠ n in atTop, Low c A n → ∀ H : ↑components, Cluster.Nearest c n H →
      ∀ I : Finset ↑components, I.card ≤ q → Covers c n ((1+δ)*dist c (central H).val) I →
      ∃ G : ↑components, 2*period G < n ∧
        dist c (central G).val < (1+δ)*dist c (central H).val ∧
        ∀ i, period G ≤ i → i ≤ 2*period G → ¬Low c A i := by
  obtain ⟨_,e,_,f⟩ := gap s w a p v q
  filter_upwards [f] with n k
  intro u H h I y b
  obtain ⟨G,l,r,_,t⟩ := k H h I y b
  have z : 2*period G < n := lt_of_not_ge fun j ↦ t n l j le_rfl u
  exact ⟨G,z,(lt_mul_of_one_lt_left (center_dist_pos s G) (by linarith only [e])).trans_le r,
    fun i m j ↦ t i m j (j.trans z.le)⟩

public theorem coverage (s : c ∉ attracting) (a : 0 < A)
    (p : 0 < δ) (v : δ ≤ 1) (q : ℕ)
    (x : ∃ᶠ n in atTop, Low c A n ∧ ∃ H : ↑components, Cluster.Nearest c n H ∧
      ∃ I : Finset ↑components, I.card ≤ q ∧ Covers c n ((1+δ)*dist c (central H).val) I ∧
      ∀ G ∈ I, 2*period G < n → ∃ i, period G ≤ i ∧ i ≤ 2*period G ∧ Low c A i) :
    Ample c := by
  by_contra w
  obtain ⟨n,⟨u,H,h,I,y,b,t⟩,z⟩ := (x.and_eventually (old s w a p v q)).exists
  obtain ⟨G,l,r,k⟩ := z u H h I y b
  obtain ⟨i,d,e,f⟩ := t G (b G (by omega) r) l
  exact k i d e f

end Twice

end
end MandelbrotArea.Periods.Surgery

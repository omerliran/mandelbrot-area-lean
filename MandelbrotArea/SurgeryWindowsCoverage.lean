module

public import MandelbrotArea.SurgeryWindowsContacts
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
# A parameter count test at records of the dynamical derivative
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Windows

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Blocks Punctures.Contacts
open Ramified.Landing.FullPull

variable {J : ℕ} {Y T : ℝ}

public theorem coverage (s : c ∈ exceptional) (a : 1 ≤ A)
    (p : 0 < δ) (v : δ ≤ 1) (q : ℕ)
    (x : ∃ᶠ n in atTop, Low c A n ∧ ∃ H : ↑components, Cluster.Nearest c n H ∧
      Young c n ((1+δ)*dist c (central H).val) ∧
      ∃ I : Finset ↑components, I.card ≤ q ∧ Covers c n ((1+δ)*dist c (central H).val) I) :
    Ample c := by
  by_contra w
  obtain ⟨n,⟨u,H,h,y,I,e,b⟩,z⟩ := (x.and_eventually (many s w a p v q)).exists
  exact e.not_gt (z u H h y I b)

public theorem old (s : c ∈ exceptional) (w : ¬Ample c) (a : 1 ≤ A)
    (p : 0 < δ) (v : δ ≤ 1) (q : ℕ) :
    ∀ᶠ n in atTop, Low c A n → ∀ H : ↑components, Cluster.Nearest c n H →
      ∀ I : Finset ↑components, I.card ≤ q → Covers c n ((1+δ)*dist c (central H).val) I →
      ∃ G : ↑components, 2*period G ≤ n ∧
        dist c (central G).val < (1+δ)*dist c (central H).val := by
  filter_upwards [many s w a p v q] with n z
  intro u H h I e b
  by_contra! k
  apply e.not_gt
  exact z u H h (fun G _ d ↦ by_contra fun t ↦ d.not_ge (k G (not_lt.mp t))) I b

end Windows

end
end MandelbrotArea.Periods.Surgery

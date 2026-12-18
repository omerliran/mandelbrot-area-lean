module

public import MandelbrotArea.SurgerySingleDeepBound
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
# Precritical clearance is only needed through the first half
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace SingleDeep

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Ramified.Landing.FullPull


@[expose] public def Half (c : ℂ) (m : ℕ) (r : ℝ) :=
  ∀ y, Earlier c (m/2) y → 10^126*(64*r)^2 ≤ dist y c

namespace Half
variable (a₀ : Half c m r)
include a₀

public lemma after (s : c ∉ attracting) (p : 0 < r)
    (b : m/2 ≤ i) (t : ‖critical i c‖ ≤ 64*r)
    (l : i < j) (v : j < m) : 64*r ≤ ‖critical j c‖ := by
  have k : dist (critical (i+1) c) c ≤ (64*r)^2 := by
    rw [Gap.square_distance]
    exact pow_le_pow_left₀ (norm_nonneg _) t _
  have y := disk_clear s (by positivity) a₀ k (show j-(i+1)<m/2 by omega)
  rwa [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l,← critical_eq] at y

public lemma location (s : c ∉ attracting) (p : 0 < r)
    (t : ‖critical i c‖ ≤ 64*r) : m/2 ≤ i := by
  by_contra! v
  linarith only [earlier_clear s (by positivity) a₀ v,t,p]

public theorem simple (s : c ∉ attracting) (p : 0 < r)
    (u : j < m) (b : ‖critical j c‖ ≤ r) :
    Simple c j m r := by
  have d := a₀.location s p (show ‖critical j c‖ ≤ 64*r by linarith only [b,p])
  refine ⟨s,p,by omega,?_,?_,b⟩
  · intro i t
    by_contra! l
    have h : ‖critical i c‖ ≤ 64*r := by linarith only [l,p]
    linarith only [a₀.after s p (a₀.location s p h) h t u,b,p]
  intro i t
  rw [critical_eq,← iterate_add_apply,← critical_eq]
  have y := a₀.after s p d (by linarith only [b,p]) (by omega) t
  linarith only [y,p]

end Half

end SingleDeep

end
end MandelbrotArea.Periods.Surgery

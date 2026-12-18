module

public import MandelbrotArea.SurgeryCascadeEvery
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Two distinct periods always fit a thin annulus at late derivative records if coverage fails
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Cascade

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open Ramified.Landing.FullPull


public theorem two (s : c ∈ exceptional) (w : ¬Ample c) (a : 1 ≤ A) (e : 0 < δ) :
    ∀ᶠ n in atTop, Low c A n → ∀ H : ↑components, Cluster.Nearest c n H →
      ∃ G : ↑components, period G ≠ period H ∧ period G ≤ min n (2*period H) ∧
        dist c (central G).val < (1+δ)*dist c (central H).val := by
  obtain ⟨N,t⟩ := eventually_atTop.1 (obstruction s w a e)
  filter_upwards [Double.neighbors s.2 w e,eventually_ge_atTop (2*N)] with n v l
  intro h H f
  have r := f.1
  rcases le_or_gt (2*period H) n with j|j
  · obtain ⟨G,u,d⟩ := v H f
    have p := period_pos H
    exact ⟨G,by omega,by omega,by
      linarith only [d,dist_triangle_right c (central G).val (central H).val]⟩
  have k : Cluster.Nearest c (period H) H := ⟨le_rfl,fun G b ↦ f.2 G (b.trans r)⟩
  have b := t (period H) (by omega) H (n-period H) rfl k (by omega)
    (by rwa [Nat.add_sub_of_le r])
  by_contra! p
  apply b
  intro G i d
  rw [Nat.add_sub_of_le r] at i
  exact by_contra fun y ↦ d.not_ge (p G y (by omega))

public theorem single_period (s : c ∈ exceptional) (a : 1 ≤ A) (e : 0 < δ)
    (u : ∃ᶠ n in atTop, Low c A n ∧ ∃ H : ↑components, Cluster.Nearest c n H ∧
      ∀ G : ↑components, period G ≤ min n (2*period H) →
        dist c (central G).val < (1+δ)*dist c (central H).val → period G = period H) :
    Ample c := by
  by_contra w
  obtain ⟨n,⟨h,H,l,m⟩,b⟩ := (u.and_eventually (two s w a e)).exists
  obtain ⟨G,k,r,d⟩ := b h H l
  exact k (m G r d)

end Cascade

end
end MandelbrotArea.Periods.Surgery

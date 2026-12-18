module

public import MandelbrotArea.AnnularMass
public import MandelbrotArea.DerivativeSeries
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Nonsummability for all infinitely renormalizable parameters

The inverse derivative series diverges even after restricting
to univalent returns into any prescribed disk around zero.
The reciprocal parameter response series diverges as well.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

public theorem avoid_finite (h : InfiniteReturns c) (p : 0 < ε) (I : Finset ℕ) :
    ∃ r, 0 < r ∧ r ≤ ε ∧ ∀ i ∈ I, r < ‖critical i c‖ := by
  have t : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i ∈ I, r < ‖critical i c‖ :=
    (eventually_all_finset I).mpr fun i _ ↦
      (eventually_lt_nhds (norm_pos_iff.mpr (h.no_center i))).filter_mono nhdsWithin_le_nhds
  apply Eventually.exists (f:=𝓝[>] (0:ℝ))
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds p).filter_mono nhdsWithin_le_nhds,
    t] with r a b d using ⟨a,b.le,d⟩

public theorem local_divergence (h : InfiniteReturns c) (p : 0 < ε) {u : ℕ → ℝ}
    (t : ∀ i, Eligible c i → ‖critical i c‖ ≤ ε → ‖(dyn c (i+1))⁻¹‖ ≤ u i) :
    ¬ Summable u := by
  intro a
  obtain ⟨C,v,l⟩ := annular_mass
  obtain ⟨I,k⟩ := summable_iff_vanishing_norm.mp a C v
  obtain ⟨r,b,m,d⟩ := avoid_finite h p I
  obtain ⟨ρ,_,j,J,o,q⟩ := l c h r b
  have u₀ : Disjoint J I := Finset.disjoint_left.mpr fun i g f ↦
    (d i f).not_ge ((o _ g).2.2.trans j)
  exact (k _ u₀).not_ge ((q.le.trans (Finset.sum_le_sum fun i g ↦
    t i (o _ g).1 (((o _ g).2.2.trans j).trans m))).trans (le_abs_self _))

public theorem divergence (h : InfiniteReturns c) :
    ¬Summable (fun i ↦ ‖(dyn c i)⁻¹‖) ∧ ¬Summable (SummableOrbit.response c) := by
  have t : ¬Summable (fun i ↦ ‖(dyn c i)⁻¹‖) := fun s ↦
    local_divergence h (ε:=1) one_pos (u:=fun i ↦ ‖(dyn c (i+1))⁻¹‖)
      (fun i _ _ ↦ le_rfl) (s.comp_injective (fun _ _ f ↦ Nat.succ.inj f))
  exact ⟨t,fun a ↦ t (SummableOrbit.inverse_of_response a)⟩

public theorem large_response (h : InfiniteReturns c) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, SummableOrbit.response c i) atTop atTop :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun _ ↦ (SummableOrbit.response_pos _ _).le)).mp (divergence h).2

end
end MandelbrotArea.Periods.Renorm.Contraction

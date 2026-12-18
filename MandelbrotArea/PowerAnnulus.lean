module

public import MandelbrotArea.PowerLoss
public import MandelbrotArea.ComplexDivergence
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
# Local inverse derivative divergence above exponent two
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

variable {X : ℕ → ℂ} {F : ℕ → ℝ}

variable {α β C κ : ℝ}

/-- The same exponent works for all parameters and all levels. The annulus lies within
    a constant multiple of the outer radius of the central little filled Julia set. -/
public theorem power_levels :
    ∃ β κ : ℝ, 2 < β ∧ 0 < κ ∧
      ∀ {c n U V}, InfiniteReturns c → Level c (n+1) U V →
        ∃ R, 0 < R ∧ IsGreatest (norm '' filled ((quad c)^[n+1]) U) R ∧
          ∃ ρ, 0 < ρ ∧ ρ ≤ 256*R ∧ ∃ I : Finset ℕ,
            (∀ i ∈ I, i ≤ n ∧ Eligible c i ∧
              ρ/2 < ‖critical i c‖ ∧ ‖critical i c‖ ≤ ρ) ∧
            κ < ∑ i ∈ I, ‖(dyn c (i+1))⁻¹‖ ^ β := by
  obtain ⟨β,l,h⟩ := crossing_power
  obtain ⟨κ,p,t⟩ := h (1/8) (by norm_num)
  refine ⟨β,κ,l,p,?_⟩
  intro c n U V s v
  obtain ⟨R,r,g,j,d,_,_,m,y⟩ := level_loss s v
  obtain ⟨ρ,w,k,I,b,e⟩ := t s (by positivity) m y
  refine ⟨_,r,g,_,w,by linarith,I,fun i o ↦ ?_,e⟩
  obtain ⟨a,⟨_,B⟩,q⟩ := b i o
  exact ⟨by omega,B.eligible,q⟩

public theorem power_annuli :
    ∃ β κ : ℝ, 2 < β ∧ 0 < κ ∧ ∀ c, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
      ∃ ρ, 0 < ρ ∧ ρ ≤ δ ∧ ∃ I : Finset ℕ,
        (∀ i ∈ I, Eligible c i ∧ ρ/2 < ‖critical i c‖ ∧ ‖critical i c‖ ≤ ρ) ∧
        κ < ∑ i ∈ I, ‖(dyn c (i+1))⁻¹‖ ^ β := by
  obtain ⟨β,l,h⟩ := crossing_power
  obtain ⟨τ,q,b⟩ := arbitrarily_small
  obtain ⟨κ,p,t⟩ := h τ q
  refine ⟨β,κ,l,p,fun c s δ u ↦ ?_⟩
  obtain ⟨R,r,g,_,_,_,m,y⟩ := b c s (δ/128) (by positivity)
  obtain ⟨ρ,w,k,I,a,e⟩ := t s r m y
  refine ⟨_,w,by linarith,I,fun i o ↦ ?_,e⟩
  obtain ⟨_,⟨_,B⟩,d⟩ := a i o
  exact ⟨B.eligible,d⟩

public theorem local_power_divergence :
    ∃ β : ℝ, 2 < β ∧ ∀ c, InfiniteReturns c → ∀ ε : ℝ, 0 < ε → ∀ u : ℕ → ℝ,
      (∀ i, Eligible c i → ‖critical i c‖ ≤ ε → ‖(dyn c (i+1))⁻¹‖ ^ β ≤ u i) →
        ¬ Summable u := by
  obtain ⟨β,κ,l,v,b⟩ := power_annuli
  refine ⟨β,l,fun c h ε p u t a ↦ ?_⟩
  obtain ⟨I,k⟩ := summable_iff_vanishing_norm.mp a κ v
  obtain ⟨r,y,m,d⟩ := avoid_finite h p I
  obtain ⟨ρ,_,j,J,o,q⟩ := b c h r y
  have u₀ : Disjoint J I := Finset.disjoint_left.mpr fun i g f ↦
    (d i f).not_ge ((o _ g).2.2.trans j)
  exact (k _ u₀).not_ge ((q.le.trans (Finset.sum_le_sum fun i g ↦
    t i (o _ g).1 (((o _ g).2.2.trans j).trans m))).trans (le_abs_self _))

public theorem power_divergence :
    ∃ β : ℝ, 2 < β ∧ ∀ c, InfiniteReturns c →
      ¬Summable (fun i ↦ ‖(dyn c i)⁻¹‖ ^ β) := by
  obtain ⟨β,p,t⟩ := local_power_divergence
  exact ⟨β,p,fun c s a ↦ t c s 1 one_pos (fun i ↦ ‖(dyn c (i+1))⁻¹‖ ^ β)
    (fun _ _ _ ↦ le_rfl) (a.comp_injective fun _ _ h ↦ Nat.succ.inj h)⟩

end
end MandelbrotArea.Periods.Renorm.Contraction

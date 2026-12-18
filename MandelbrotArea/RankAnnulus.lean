module

public import MandelbrotArea.PowerAnnulus
public import MandelbrotArea.WeakPower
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
# Finite collections of small derivatives at a single critical scale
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

public theorem rank_annuli :
    ∃ θ K : ℝ, 0 < θ ∧ θ < 1/2 ∧ 0 < K ∧ ∀ c, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
      ∃ ρ, 0 < ρ ∧ ρ ≤ δ ∧ ∃ I : Finset ℕ, I.Nonempty ∧
        ∀ i ∈ I, Eligible c i ∧ ρ/2 < ‖critical i c‖ ∧ ‖critical i c‖ ≤ ρ ∧
          ‖dyn c (i+1)‖ ≤ K*(I.card:ℝ)^θ := by
  obtain ⟨β,κ,v,t,a⟩ := power_annuli
  obtain ⟨θ,K,y,z,k,g⟩ := Rank.subroot v t
  refine ⟨θ,K,y,z,k,fun c s δ p ↦ ?_⟩
  obtain ⟨ρ,r,d,I,l,m⟩ := a c s δ p
  simp_rw [norm_inv] at m
  obtain ⟨J,j,e,b⟩ := g (D:=fun i ↦ ‖dyn c (i+1)‖) m
  refine ⟨_,r,d,J,e,fun i f ↦ ?_⟩
  obtain ⟨w,u,h⟩ := l i (j f)
  exact ⟨w,u,h,b i f⟩

public theorem rank_levels :
    ∃ θ K : ℝ, 0 < θ ∧ θ < 1/2 ∧ 0 < K ∧
      ∀ {c n U V}, InfiniteReturns c → Level c (n+1) U V →
        ∃ R, 0 < R ∧ IsGreatest (norm '' filled ((quad c)^[n+1]) U) R ∧
          ∃ ρ, 0 < ρ ∧ ρ ≤ 256*R ∧ ∃ I : Finset ℕ, I.Nonempty ∧
            ∀ i ∈ I, i ≤ n ∧ Eligible c i ∧
              ρ/2 < ‖critical i c‖ ∧ ‖critical i c‖ ≤ ρ ∧
              ‖dyn c (i+1)‖ ≤ K*(I.card:ℝ)^θ := by
  obtain ⟨β,κ,v,t,a⟩ := power_levels
  obtain ⟨θ,K,y,z,k,g⟩ := Rank.subroot v t
  refine ⟨θ,K,y,z,k,?_⟩
  intro c n U V s h
  obtain ⟨R,p,u,ρ,r,d,I,l,m⟩ := a s h
  simp_rw [norm_inv] at m
  obtain ⟨J,j,e,b⟩ := g (D:=fun i ↦ ‖dyn c (i+1)‖) m
  refine ⟨_,p,u,_,r,d,J,e,fun i f ↦ ?_⟩
  obtain ⟨w,q,a₁,h₁⟩ := l i (j f)
  exact ⟨w,q,a₁,h₁,b i f⟩

end
end MandelbrotArea.Periods.Renorm.Contraction

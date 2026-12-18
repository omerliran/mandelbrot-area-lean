module

public import MandelbrotArea.RimReturnGapExtendBand
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Descending one label whether or not a regular return was found
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

namespace Extension
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

public theorem descend_interval (s : 1 ≤ T) (p : 0 < κ)
    (q : 32768*κ ≤ 1) (v : 1024*κ*(T+1) ≤ 1)
    (r : 0 < R) (t : 0 < d) (z : d ≤ 1) (a : 0 < δ) (b : δ ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ {c : ℂ} {n k l : ℕ} {L η ξ μ : ℝ}, Guided c n k L η →
        InfiniteReturns c → R ≤ μ → μ ≤ T → ξ+2*μ ≤ T → Rich c k L κ l ξ μ θ →
        Rich c k L κ (l+1) ξ μ d ∨
        ∃ y : ℝ, y+2*(d/1024/256) ≤ T ∧ Rich c k L κ (l+1) y (d/1024/256) δ := by
  have T₀ := one_pos.trans_le s
  let α := d/1024
  let ρ := d/(4*T)
  have A : 0 < α := by unfold α; positivity
  have A' : 16*α ≤ 1 := by unfold α;linarith only [z]
  have g : 0 < ρ := by unfold ρ; positivity
  have g' : ρ*T = d/4 := by unfold ρ;field_simp
  have u : ρ ≤ 1 := by
    unfold ρ
    rw [div_le_iff₀ (by positivity)]
    linarith only [z,s]
  obtain ⟨ε,e,K⟩ := reverse T a b A (by linarith only [A'])
  obtain ⟨ν,j,_,C⟩ := band T r p (by linarith only [q]) A A' g u e
  let σ := min ν (d/4)
  have o : 0 < σ := by unfold σ; positivity
  have O : σ ≤ d/4 := min_le_right _ _
  obtain ⟨θ,h,y,M⟩ := choose_return s p q v A o (by linarith only [z,O])
  refine ⟨θ,h,y,?_⟩
  intro c n k l L η ξ μ H S B F W N
  apply or_iff_not_imp_right.mpr
  intro X i m
  have Y : ∃ x ∈ Icc (1:ℝ) 2, |x-i| ≤ ρ ∧
      ¬ Fixed c k L κ l α ν ((ξ+x*μ)*L^2) := by
    by_contra! D
    exact X (K H (C H S B W m D))
  obtain ⟨x,w,f,Z⟩ := Y
  obtain ⟨j,J,U,V⟩ := N x w
  have μ₀ := r.le.trans B
  have P : ξ+x*μ ≤ T := by linarith only [W,mul_le_mul_of_nonneg_right w.2 μ₀]
  rcases M H S J U (mul_le_mul_of_nonneg_right P (sq_nonneg L)) V with
    ⟨q,x',L',Z',k'⟩|⟨j',j'',V',D,G⟩
  · have E : σ ≤ ν := min_le_left _ _
    exact (Z ⟨q,x',L'.mono E,Z'.trans (mul_le_mul_of_nonneg_right E (sq_nonneg L)),k'⟩).elim
  have E : |(x-i)*μ| ≤ d/4 := by
    rw [abs_mul,abs_of_nonneg μ₀,← g']
    exact mul_le_mul f F μ₀ g.le
  refine ⟨j',j''.trans J,⟨by unfold α at D;linarith only [D],?_⟩,V'⟩
  unfold α at G
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp G).1,(abs_le.mp G).2,
    mul_le_mul_of_nonneg_right (abs_le.mp E).1 (sq_nonneg L),
    mul_le_mul_of_nonneg_right (abs_le.mp E).2 (sq_nonneg L),
    mul_le_mul_of_nonneg_right O (sq_nonneg L),mul_nonneg t.le (sq_nonneg L)]

end Extension

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

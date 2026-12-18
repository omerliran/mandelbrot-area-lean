module

public import MandelbrotArea.RimReturnGapSweepBand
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
# Adding strictly shorter labels across a projected interval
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

namespace Sweep
open Extension ContactsAtScale
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

@[expose] public def Projects (c : ℂ) (k : ℕ) (f : ℂ → ℝ)
    (L κ : ℝ) (l : ℕ) (T R τ θ : ℝ) :=
  ∀ i ∈ Icc (1:ℝ) 2, ∃ j ≤ k+1, ∃ z,
    Sample f z L T (τ+i*R) θ ∧ AtPoint c (quad c z) j L θ ∧ High c k L κ l j

public theorem shorter (s : 1 ≤ T) (r : 0 < R) (p : 0 < κ)
    (q : 32768*κ ≤ 1) (v : 1024*κ*(T^2+1) ≤ 1)
    (t : 0 < d) (z : d ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ {c : ℂ} {k l : ℕ} {L τ : ℝ} {f : ℂ → ℝ},
        Base c k L → InfiniteReturns c → Test f →
        Projects c k f L κ l T R τ θ → Projects c k f L κ (l+1) T R τ d := by
  let α := d/1024
  let ρ := min 1 (d/(4*R))
  have A : 0 < α := by unfold α; positivity
  have A' : 16*α ≤ 1 := by unfold α;linarith only [z]
  have g : 0 < ρ := by unfold ρ; positivity
  have g' : ρ*R ≤ d/4 := by
    have Q : ρ ≤ d/(4*R) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity)).mp Q]
  obtain ⟨ν,j,_,C⟩ := no_band s r p (by linarith only [q]) A A' g (min_le_left _ _)
  let σ := min ν (d/4)
  have o : 0 < σ := by unfold σ; positivity
  have O : σ ≤ d/4 := min_le_right _ _
  obtain ⟨θ,h,_,M⟩ := refine_point (one_le_pow₀ s) p q v A o (by linarith only [z,O])
  let θ₀ := min θ σ
  have u : 0 < θ₀ := lt_min h o
  have U : θ₀ ≤ σ := min_le_right _ _
  have E : σ ≤ ν := min_le_left _ _
  have F : θ₀ ≤ θ := min_le_left _ _
  refine ⟨θ₀,u,by linarith only [U,O,z],?_⟩
  intro c k l L τ f H S W N i m
  have P := H.pos
  have Y : ∃ x ∈ Icc (1:ℝ) 2, |x-i| ≤ ρ ∧
      ¬ ∃ z, Sample f z L T (τ+x*R) ν ∧ Nearby c (quad c z) k L κ l α ν := by
    by_contra D
    apply C H S W m (l:=l) (τ:=τ)
    intro x y g
    exact Classical.byContradiction (fun T ↦ D ⟨x,y,g,T⟩)
  obtain ⟨x,w,b,Z⟩ := Y
  obtain ⟨j,J,y,⟨a₁,a₂,a₃⟩,B,V⟩ := N x w
  have B' : AtPoint c (quad c y) j L θ :=
    ⟨B.1.trans F,B.2.trans (mul_le_mul_of_nonneg_right F (sq_nonneg L))⟩
  rcases M H S J B' (bound a₂) V with ⟨q,x',L',Z',k'⟩|⟨j',j'',V',D,G⟩
  · exact (Z ⟨y,⟨a₁,a₂,a₃.trans (mul_le_mul_of_nonneg_right (U.trans E) P.le)⟩,
      q,x',L'.mono E,Z'.trans (mul_le_mul_of_nonneg_right E (sq_nonneg L)),k'⟩).elim
  have G' : σ+16*α ≤ d := by unfold α;linarith only [O,t]
  refine ⟨j',j''.trans J,y,⟨a₁,a₂,?_⟩,
    ⟨by unfold α at D;linarith only [D],G.trans (mul_le_mul_of_nonneg_right G' (sq_nonneg L))⟩,V'⟩
  have B₀ : |(x-i)*R| ≤ d/4 := by
    rw [abs_mul,abs_of_pos r]
    exact (mul_le_mul_of_nonneg_right b r.le).trans g'
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp a₃).1,(abs_le.mp a₃).2,
    mul_le_mul_of_nonneg_right (abs_le.mp B₀).1 P.le,
    mul_le_mul_of_nonneg_right (abs_le.mp B₀).2 P.le,
    mul_le_mul_of_nonneg_right (U.trans O) P.le,mul_pos t P]

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

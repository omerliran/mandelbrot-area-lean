module

public import MandelbrotArea.RimReturnGapExtendAcross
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
# An interval of weak critical radii with longer labels recorded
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

@[expose] public def High (c : ℂ) (k : ℕ) (L κ : ℝ) (b j : ℕ) :=
  ∃ I : Finset ℕ, b ≤ I.card ∧ ∀ q ∈ I, j < q ∧ Label c k L κ q

public lemma High.mono (h : High c k L κ b j) (a : i ≤ j) : High c k L κ b i := by
  obtain ⟨I,v,u⟩ := h
  exact ⟨I,v,fun q g ↦ ⟨a.trans_lt (u _ g).1,(u _ g).2⟩⟩

public lemma High.insert (h : High c k L κ b q) (g : Label c k L κ q)
    (v : j < q) : High c k L κ (b+1) j := by
  obtain ⟨I,w,u⟩ := h
  have f : q ∉ I := fun e ↦ lt_irrefl q (u _ e).1
  refine ⟨Insert.insert q I,by rw [Finset.card_insert_of_notMem f];omega,?_⟩
  intro l o
  rcases Finset.mem_insert.mp o with rfl|i
  · exact ⟨v,g⟩
  exact ⟨v.trans (u _ i).1,(u _ i).2⟩

@[expose] public def Rich (c : ℂ) (k : ℕ) (L κ : ℝ) (b : ℕ) (ξ μ θ : ℝ) :=
  ∀ t ∈ Icc (1:ℝ) 2, ∃ j ≤ k+1,
    AtRadius c j L ((ξ+t*μ)*L^2) θ ∧ High c k L κ b j

public lemma inside (p : 0 < R) (h : R ≤ dist x c) :
    ∃ y ∈ sphere c R, dist y x ≤ dist x c - R := by
  let r := dist x c
  have a : 0 < r := p.trans_le h
  let y := c + ((R/r:ℝ):ℂ)*(x-c)
  have g : R/r ≤ 1 := (div_le_one a).mpr h
  refine ⟨y,?_,?_⟩
  · unfold y
    rw [mem_sphere,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (by positivity),← dist_eq_norm]
    exact div_mul_cancel₀ _ a.ne'
  have v : y-x = (((R/r-1:ℝ):ℂ))*(x-c) := by
    unfold y
    rw [Complex.ofReal_sub,Complex.ofReal_one]
    ring
  rw [dist_eq_norm y x,v,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr g),← dist_eq_norm]
  change -(R/r-1)*r ≤ r-R
  rw [neg_mul,sub_mul,div_mul_cancel₀ _ a.ne']
  linarith

end Extension

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

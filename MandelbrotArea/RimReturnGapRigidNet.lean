module

public import MandelbrotArea.RimReturnGapRigidRadial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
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
# A full interval of weak critical returns in one radial coordinate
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

public lemma AtRadius.mono (h : AtRadius c j L ξ ε) (t : ε ≤ δ) :
    AtRadius c j L ξ δ :=
  ⟨h.1.trans t,h.2.trans (mul_le_mul_of_nonneg_right t (sq_nonneg _))⟩

@[expose] public def Net (c : ℂ) (k : ℕ) (L r ε : ℝ) :=
  ∀ t ∈ Icc (1:ℝ) 2, ∃ j ≤ k+1, AtRadius c j L (t*r^2) ε

public theorem net (s : InfiniteReturns c) (h : Marked c y k L T) (t : 1 ≤ T)
    (g : Guided c n k L η) (u : 0 < k) (e : Excluded c δ A)
    (a : 2*T^2 ≤ A) (b : 2*T*L < δ)
    (q : 0 < ε) (o : T ≤ A*ε) (v : ε ≤ 1) :
    ∃ r : ℝ, L ≤ 2*r ∧ r ≤ T*L ∧ Net c k L r (cost T*ε) := by
  classical
  have p := g.pos
  obtain ⟨r,l,j,w,i,y₀,z⟩ := minimum h t g u e a
    (by linarith only [b,show 0 < T*L by positivity])
  refine ⟨r,l,j,?_⟩
  intro d m
  let R := Real.sqrt d*r
  have r₀ : 0 < r := by linarith only [p,l]
  have W : 0 < R := by
    have D := one_pos.trans_le m.1
    unfold R; positivity
  have F : R^2 = d*r^2 := by
    unfold R
    rw [mul_pow,Real.sq_sqrt (zero_le_one.trans m.1)]
  have U : r ≤ R := le_of_sq_le_sq (by
    rw [F];exact le_mul_of_one_le_left (sq_nonneg r) m.1) W.le
  have V : R ≤ 2*r := le_of_sq_le_sq (by
    rw [F,mul_pow]
    exact mul_le_mul_of_nonneg_right (by linarith only [m.2]) (sq_nonneg _)) (by positivity)
  have H : ∃ j < k, ‖(quad c)^[j] y‖ ≤ R := ⟨i,y₀,z.le.trans U⟩
  let m := Nat.find H
  obtain ⟨m₀,m₁⟩ := Nat.find_spec H
  have A₀ : R ≤ 2*T*L := by linarith only [V,j]
  obtain ⟨n₀,n₁⟩ := h.enter t s p e q o m₀ m₁
    (fun a l ↦ le_of_not_ge (fun g ↦ Nat.find_min H l ⟨l.trans m₀,g⟩))
    (fun a l ↦ by linarith only [V,w a l,r₀]) W A₀ (A₀.trans_lt b)
  rw [← F]
  exact ⟨m+1,by unfold m;omega,h.radial t p m₀.le A₀ m₁ q v n₀ n₁⟩

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

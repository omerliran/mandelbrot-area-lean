module

public import MandelbrotArea.RimReturnGapRigidFinite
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
# Uniform convergence to the identity on a disk of fixed relative size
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

/-- Uniform approach to the identity on a fixed relative disk, along
arbitrarily late samples retaining any additional restriction V. -/
public theorem uniform_on_disk (p : 0 < η) (q : η < 1) :
    ∃ T κ : ℝ, 1 ≤ T ∧ 0 < κ ∧ κ < 1 ∧
      ∀ {c : ℂ} {V : ℕ → ℕ → ℝ → Prop}, InfiniteReturns c → NoTwelve c →
        (∃ᶠ k in atTop, ∃ n L, V n k L ∧ Guided c n k L η) →
          ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ ε > 0, ∃ᶠ k in atTop, ∃ n L,
            V n k L ∧ Guided c n k L η ∧ Stationary c k L κ T α ε := by
  obtain ⟨T,t,W⟩ := weak p q
  let κ : ℝ := 1/(32768*(2*T^2+1))
  have a : 0 < κ := by unfold κ; positivity
  have b : 32768*κ ≤ 1 := by unfold κ; field_simp; linarith only [sq_nonneg T]
  have v : 1024*κ*(2*T^2+1) ≤ 1 := by unfold κ;field_simp;norm_num
  refine ⟨T,κ,t,a,by linarith only [b],?_⟩
  intro c V S N F
  let A (α ε : ℝ) (k : ℕ) := ∃ n L, V n k L ∧ Guided c n k L η ∧
    Stationary c k L κ T α ε
  by_contra H
  have B (α : ℝ) : ∃ ε : ℝ, 0 < ε ∧ (0 < α → α ≤ 1 → ∀ᶠ k in atTop, ¬ A α ε k) := by
    by_cases D : 0 < α ∧ α ≤ 1
    · by_contra! G
      exact H ⟨α,D.1,D.2,fun ε j ↦ (G ε j).2.2⟩
    exact ⟨1,one_pos,fun l j ↦ (D ⟨l,j⟩).elim⟩
  choose e E using B
  obtain ⟨θ,d,_,U,y,D⟩ := finite t a b v (e:=e) (fun α _ ↦ (E α).1)
  have R : ∀ᶠ k in atTop, ∀ α ∈ U, ¬ A α (e α) k := by
    rw [eventually_all_finset]
    exact fun α l ↦ (E α).2 (y _ l).1 (y _ l).2
  obtain ⟨k,⟨n,L,u,h⟩,Z,K⟩ := (F.and_eventually (R.and (W S N θ d))).exists
  obtain ⟨r,l,o,Y⟩ := K h
  obtain ⟨α,i,M⟩ := D h S l o Y
  exact Z α i ⟨n,L,u,h,M⟩

/-- No restriction to real parameters. All constants except the small
disk radius and the supply bound are chosen independently of c. -/
public theorem alternative :
    ∃ A η T κ : ℝ, 1 ≤ A ∧ 0 < η ∧ η < 1 ∧ 1 ≤ T ∧ 0 < κ ∧ κ < 1 ∧
      ∀ c : ℂ, InfiniteReturns c → (∃ B : ℝ, 0 < B ∧ Supply c B) ∨
        ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ ε > 0, ∃ᶠ k in atTop, ∃ n L,
          Low c A n ∧ Guided c n k L η ∧ Stationary c k L κ T α ε := by
  obtain ⟨A,η,t,p,q,W⟩ := guided_samples
  obtain ⟨T,κ,a,b,v,F⟩ := uniform_on_disk p q
  refine ⟨A,η,T,κ,t,p,q,a,b,v,?_⟩
  intro c S
  apply or_iff_not_imp_left.mpr
  intro N
  apply F S N
  exact (W c S 1 one_pos).mono (fun _ x ↦ x.2)

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

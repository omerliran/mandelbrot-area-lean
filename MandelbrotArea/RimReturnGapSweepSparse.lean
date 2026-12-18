module

public import MandelbrotArea.RimReturnGapSweepInterval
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
# A uniform gap in every Lipschitz projection of the weak critical images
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

public theorem gap (t : 1 ≤ T) (r : 0 < R) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ {c : ℂ} {k : ℕ} {L τ : ℝ} {f : ℂ → ℝ},
        Base c k L → InfiniteReturns c → Test f →
        ∃ i ∈ Icc (1:ℝ) 2, ∀ j ≤ k+1, ∀ z,
          Sample f z L T (τ+i*R) θ → ¬ AtPoint c (quad c z) j L θ := by
  let κ := 1/(32768*(T^2+1))
  have p : 0 < κ := by unfold κ; positivity
  have q : 32768*κ ≤ 1 := by unfold κ;field_simp;linarith only [sq_nonneg T]
  have v : 1024*κ*(T^2+1) ≤ 1 := by unfold κ;field_simp;norm_num
  obtain ⟨M,B⟩ := Base.label_ceiling p (by linarith only [q])
  have G (m b : ℕ) (h : M ≤ m+b) :
      ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
        ∀ {c : ℂ} {k : ℕ} {L τ : ℝ} {f : ℂ → ℝ},
          Base c k L → InfiniteReturns c → Test f → ¬ Projects c k f L κ b T R τ θ := by
    induction m generalizing b with
    | zero =>
      refine ⟨1,one_pos,le_rfl,?_⟩
      intro c k L τ f H S _ N
      obtain ⟨_,_,_,_,_,I,u,P⟩ := N 1 ⟨le_rfl,by norm_num⟩
      have := B H S (I:=I) (fun i a ↦ (P i a).2)
      omega
    | succ m ih =>
      obtain ⟨d,a,l,V⟩ := ih (b+1) (by omega)
      obtain ⟨θ,x,y,K⟩ := shorter t r p q v a l
      exact ⟨θ,x,y,fun H S W N ↦ V H S W (K H S W N)⟩
  obtain ⟨θ,a,b,D⟩ := G M 0 (by omega)
  refine ⟨θ,a,b,?_⟩
  intro c k L τ f H S W
  by_contra! N
  apply D H S W (τ:=τ)
  intro i o
  obtain ⟨j,J,z,Z,V⟩ := N i o
  exact ⟨j,J,z,Z,V,∅,by simp⟩

public theorem sparse (t : 1 ≤ T) (r : 0 < R) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ {c : ℂ} {k : ℕ} {L : ℝ}, Base c k L → InfiniteReturns c →
        ∀ (f : ℂ → ℝ), Test f → ∀ τ : ℝ,
        ∃ i ∈ Icc (1:ℝ) 2, ∀ j ≤ k, ‖critical j c‖ ≤ T*L →
          ‖dyn c (j+1)‖ ≤ θ → θ*L < |f (critical j c)-(τ+i*R)*L| := by
  obtain ⟨θ,a,u,G⟩ := gap t r
  refine ⟨θ,a,u,?_⟩
  intro c k L h s f F τ
  obtain ⟨i,o,H⟩ := G h s F (τ:=τ)
  refine ⟨i,o,?_⟩
  intro j l p e
  by_contra! W
  apply H (j+1) (by omega) _ ⟨h.earlier _ l,p,W⟩
  refine ⟨e,?_⟩
  rw [critical_eq,critical_eq,iterate_succ_apply',dist_self]
  positivity

public lemma distance_test (x : ℂ) : Test (fun z ↦ dist z x) :=
  fun y z ↦ by linarith only [dist_triangle y z x]

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

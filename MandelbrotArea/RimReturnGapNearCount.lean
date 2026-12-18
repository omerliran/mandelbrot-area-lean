module

public import MandelbrotArea.RimReturnGapNearSpacing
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
# Counting marked periodic points at a fixed inverse radius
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

namespace NearlyNeutral
variable {N : ℕ}

/-- A return time with a periodic point on a disk of bounded displacement. -/
@[expose] public def Tracked (c : ℂ) (k : ℕ) (L T κ α : ℝ) (y : ℕ × ℂ) : Prop :=
  Label c k L κ y.1 ∧ (quad c)^[y.1] y.2 = y.2 ∧
    ∃ x : ℂ, L^2 ≤ dist x c ∧ dist x c ≤ T*L^2 ∧ Disk c x y.1 L α 4 ∧
      dist y.2 x ≤ α*L^2/64

public theorem count (t : 1 ≤ T) (p : 0 < κ) (w : κ < 1) (a : 0 < α) (v : α ≤ 1) :
    ∃ J : ℕ, ∀ {c : ℂ} {k : ℕ} {L : ℝ} {I : Finset (ℕ × ℂ)},
      Base c k L → InfiniteReturns c → (∀ y ∈ I, Tracked c k L T κ α y) → I.card ≤ J := by
  classical
  obtain ⟨M,G⟩ := Base.label_ceiling p w
  obtain ⟨N,K⟩ := few t a v
  obtain ⟨J,H⟩ := group T (show 0 < α/64 by positivity) M N
  refine ⟨J,?_⟩
  intro c k L I B s u
  by_contra! l
  let Y := fun i : Fin (J+1) ↦ I.equivFin.symm (Fin.castLE l i)
  let Q := fun i ↦ (Y i).val.1
  let Z := fun i ↦ (Y i).val.2
  have F (i) := u _ (Y i).property
  choose X e f O D using fun i ↦ (F i).2.2
  have r := B.pos
  have W : (Finset.univ.image Q).card ≤ M := by
    apply le_of_lt
    apply G B s
    intro q h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (F i).1
  obtain ⟨S,L₀,_,i,_,V⟩ := H (X:=X) (by positivity) f W
  apply L₀.not_ge
  have P := (F i).1
  refine K (S:=S) (Z:=Z) B s P.1 P.2.1 (e i) (f i) (O i) ?_ ?_
  · intro j a j' a' b y
    have U : Y j = Y j' :=
      Subtype.ext (Prod.ext ((V j a).1.trans (V j' a').1.symm) y)
    exact b (Fin.ext (congrArg (fun a : Fin I.card ↦ a.val) (I.equivFin.symm.injective U)))
  intro j m
  have E : (quad c)^[Q j] (Z j) = Z j := (F j).2.1
  rw [(V j m).1] at E
  refine ⟨?_,E⟩
  have h : dist (Z j) (X j) ≤ α*L^2/64 := D j
  linarith only [h,(V j m).2,dist_triangle (Z j) (X j) (X i)]

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

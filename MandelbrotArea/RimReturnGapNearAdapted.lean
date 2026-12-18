module

public import MandelbrotArea.RimReturnGapNearWeighted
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
# Concentration with quantitative control of the return disk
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

/-- One periodic point shared by many orbit visits. The integer m controls
both the gain captured and the reciprocal size of the disk of the return. -/
@[expose] public def Spot (c : ℂ) (k : ℕ) (I : Finset ℕ) (b N m : ℕ)
    (α T κ ε δ : ℝ) : Prop :=
  ∃ y : ℕ × ℂ, ∃ V : Finset ℕ, V ⊆ I ∧ N < V.card ∧
    δ/(2*((m:ℝ)+1)) ≤ (∑ i ∈ V, Contacts.gain c i) ∧
    Marked c k (α*‖critical k c‖) ((T/α)^2) κ m y ∧
      ∀ i ∈ V, ‖dyn c (i+1)‖ ≤ ε ∧ Match c k b (α*‖critical k c‖) κ 1 ε i y

public theorem Spot.mono (h : Spot c k I b N m α T κ ε δ) (v : n ≤ b) (r : j ≤ N) :
    Spot c k I n j m α T κ ε δ := by
  obtain ⟨y,V,S,u,w,H,F⟩ := h
  refine ⟨y,V,S,r.trans_lt u,w,H,fun i x ↦ ?_⟩
  obtain ⟨a,g,e,l,z⟩ := F i x
  exact ⟨a,g,e,(Nat.mul_le_mul_right _ v).trans l,z⟩

public theorem adapted (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ α κ : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < κ ∧ κ < 1 ∧
    (∀ {c : ℂ} {k : ℕ}, c ∉ attracting → Shielded c k B → Base c k (α*‖critical k c‖)) ∧
    ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
    ∀ {δ : ℝ}, 0 < δ → ∀ e : ℕ → ℝ, (∀ m, 0 < e m) →
      ∃ M : ℕ, ∀ u N : ℕ, ∀ᶠ k in atTop, Shielded c k B →
        ∀ I : Finset ℕ, (∀ i ∈ I, i ≤ k ∧ ‖critical i c‖ ≤ T*‖critical k c‖) →
        δ ≤ ∑ i ∈ I, Contacts.gain c i →
          ∃ m ≤ M, 0 < m ∧ Spot c k I u N m α T κ (e m) δ := by
  obtain ⟨α,κ,p,v,r,w,H,E⟩ := marked_weighted b t
  refine ⟨α,κ,p,v,r,w,H,?_⟩
  intro c s f δ d e o
  obtain ⟨M,F⟩ := E e o
  obtain ⟨j,_,l⟩ := Finset.exists_min_image (Finset.range (M+1)) e ⟨0,by simp⟩
  refine ⟨M,fun u N ↦ ?_⟩
  obtain ⟨θ,h,G⟩ := F u
  let ξ := min θ (e j)
  have P : 0 < ξ := lt_min h (o _)
  have Y : 0 < δ/(2*((M:ℝ)+1)) := by positivity
  filter_upwards [strong_mass s f b t (half_pos d) P,bounded s f b t Y N] with k W Z
  intro K I X D
  let A := fun i ↦ ξ ≤ ‖dyn c (i+1)‖
  have R := W K (I.filter A) (by
    intro i a
    obtain ⟨x,t⟩ := Finset.mem_filter.mp a
    exact ⟨(X i x).1,(X i x).2,t⟩)
  let U := I.filter (fun i ↦ ¬ A i)
  have L : δ/2 < ∑ i ∈ U, Contacts.gain c i := by
    rw [← Finset.sum_filter_add_sum_filter_not I A] at D
    unfold U
    linarith only [D,R]
  obtain ⟨m,J,m₀,y,V,U₀,_,C,B₀,T₀⟩ := G (I:=U) (g:=Contacts.gain c) s K (by
    intro i a
    obtain ⟨x,t⟩ := Finset.mem_filter.mp a
    exact ⟨(X i x).1,(X i x).2,(lt_of_not_ge t).le.trans (min_le_left _ _)⟩)
    (fun i _ ↦ gain_nonneg s.exceptional_mem.2 i) ((half_pos d).trans L)
  have V₀ : V ⊆ I := U₀.trans (Finset.filter_subset _ _)
  have S : 0 ≤ ∑ i ∈ V, Contacts.gain c i :=
    Finset.sum_nonneg (fun i _ ↦ gain_nonneg s.exceptional_mem.2 i)
  have Q : δ/(2*((m:ℝ)+1)) ≤ ∑ i ∈ V, Contacts.gain c i := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [S,L,C]
  refine ⟨m,J,m₀,y,V,V₀,?_,Q,B₀,fun i a ↦ ⟨?_,T₀ i a⟩⟩
  · by_contra! x
    have j := Z K V x (fun i a ↦ X i (V₀ a))
    exact j.not_ge ((div_le_div_of_nonneg_left d.le (by positivity) (by gcongr)).trans Q)
  have z : ‖dyn c (i+1)‖ < ξ := lt_of_not_ge (Finset.mem_filter.mp (U₀ a)).2
  exact z.le.trans ((min_le_right _ _).trans (l m (Finset.mem_range.mpr (by omega))))

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

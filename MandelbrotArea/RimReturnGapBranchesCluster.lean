module

public import MandelbrotArea.RimReturnGapBranchesChain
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
# Selecting a near-minimal carried position for an inverse branch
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

namespace Branches
open Packet
variable {l₀ a₁ a₂ : ℕ}

public theorem cluster (N : ℕ) (t : 1 ≤ T) (r : 0 < ρ) (v : ρ ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c x : ℂ} {m n : ℕ} {L R : ℝ} {g : ℂ → ℂ},
      InfiniteReturns c → Expansion.Pullback c x m R g → Carried c g m n → 0 < L →
      0 < n → ‖dyn c n‖ ≤ θ → dist (critical n c) c ≤ T*L^2 →
      dist (critical n c) x + ρ*L^2 < R →
      ∃ a ≤ n, Carried c g m a ∧ dist (critical a c) (critical n c) ≤ ρ*L^2 ∧
        ∃ I : Finset ℕ, N < I.card ∧ ∀ j ∈ I, Carried c g m j ∧ 0 < j ∧ j ≤ a ∧
          ‖dyn c a‖ ≤ 2*‖dyn c j‖ ∧ ‖dyn c j‖ ≤ ρ ∧
          dist (critical j c) (critical n c) ≤ ρ*L^2 := by
  classical
  obtain ⟨C,h,H⟩ := chain N (show 1 ≤ T+1 by linarith only [t])
  have z := one_pos.trans_le h
  refine ⟨ρ/(3*C),by positivity,?_⟩
  intro c x m n L R g s G B e p u w f
  rw [le_div_iff₀ (by positivity)] at u
  let U := (Finset.Icc 1 n).filter fun i ↦ Carried c g m i
  have o : n ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨p,le_rfl⟩,B⟩
  let cost := fun i ↦ dist (critical i c) (critical n c)+2*C*‖dyn c i‖*L^2
  obtain ⟨a,k,F⟩ := Finset.exists_min_image U cost ⟨n,o⟩
  obtain ⟨l,M⟩ := Finset.mem_filter.mp k
  obtain ⟨j,J⟩ := Finset.mem_Icc.mp l
  have A := F n o
  unfold cost at A
  rw [dist_self,zero_add] at A
  have d := dist_nonneg (x:=critical a c) (y:=critical n c)
  have W : C*‖dyn c a‖ ≤ C*‖dyn c n‖ := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos e)
    linarith only [A,d]
  have y := mul_le_mul_of_nonneg_right u (sq_nonneg L)
  have Z : dist (critical a c) (critical n c)+C*‖dyn c a‖*L^2 ≤ ρ*L^2 := by
    linarith only [A,y,mul_pos r (sq_pos_of_pos e),show 0 ≤ C*‖dyn c a‖*L^2 by positivity]
  have Q : dist (critical a c) (critical n c) ≤ ρ*L^2 :=
    (le_add_of_nonneg_right (by positivity)).trans Z
  have V : dist (critical a c) c ≤ (T+1)*L^2 := by
    linarith only [Q,w,dist_triangle (critical a c) (critical n c) c,
      mul_le_mul_of_nonneg_right v (sq_nonneg L)]
  obtain ⟨I,Y,K⟩ := H s G M j (by linarith only [W,u,r,v]) V
    (by linarith only [f,Z,dist_triangle (critical a c) (critical n c) x])
  refine ⟨a,J,M,Q,I,Y,?_⟩
  intro i b
  obtain ⟨P,O,D,X,E⟩ := K i b
  have T₀ := dist_triangle (critical i c) (critical a c) (critical n c)
  refine ⟨P,O,D,?_,by linarith only [X,W,u,r],by linarith only [T₀,E,Z]⟩
  have L₀ := F i (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨O,D.trans J⟩,P⟩)
  unfold cost at L₀
  apply le_of_mul_le_mul_left _ (show 0 < C*L^2 by positivity)
  linarith only [L₀,E,T₀]

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

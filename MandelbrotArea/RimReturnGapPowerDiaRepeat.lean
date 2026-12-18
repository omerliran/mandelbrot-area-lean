module

public import MandelbrotArea.RimReturnGapPowerDiaCrowd
public import MandelbrotArea.RimReturnGapPacketFraction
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
# Many separated times near the same weak terminal value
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

namespace Power
variable {u₀ b₁ γ : ℝ}

namespace Diameter
open Contact
variable {N : ℕ}

public structure Repeated (c : ℂ) (k n q : ℕ) (ε : ℝ) (I : Finset ℕ) : Prop where
  bound : ∀ i ∈ I, i ≤ n ∧ ‖dyn c (i+1)‖ ≤ ε ∧
    dist (critical i c) (critical n c) ≤ ε*‖critical k c‖
  spaced : ∀ i ∈ I, ∀ j ∈ I, i < j → q*(i+1) ≤ j+1

public theorem repeat_visits (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < ε) (q m : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {c : ℂ} {k n : ℕ}, InfiniteReturns c → Shielded c k B →
      n ≤ k → ‖critical n c‖ ≤ T*‖critical k c‖ → ‖dyn c (n+1)‖ ≤ η →
      ∃ I : Finset ℕ, I.card = m ∧ Repeated c k n q ε I := by
  induction m generalizing T ε with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro c k n _ _ _ _ _
    exact ⟨∅,rfl,by constructor <;> simp⟩
  | succ m ih =>
    have p : 1 ≤ T+ε := by linarith only [t,e]
    obtain ⟨α,a,G⟩ := ih p (half_pos e)
    obtain ⟨η,u,F⟩ := Packet.shielded (q+2) b t (lt_min a (half_pos e))
    refine ⟨min η ε,lt_min u e,?_⟩
    intro c k n s h l r w
    obtain ⟨j,y,z,o,v,_⟩ := F s h l (le_min_iff.mp w).1 r
    have X := v.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
    have J : ‖critical j c‖ ≤ (T+ε)*‖critical k c‖ := by
      have W := dist_triangle (critical j c) (critical n c) 0
      rw [dist_zero_right,dist_zero_right] at W
      linarith only [W,r,X,mul_pos e (norm_pos_iff.mpr (s.no_center k))]
    obtain ⟨I,L,H⟩ := G s h (y.trans l) J (le_min_iff.mp o).1
    rw [Nat.add_mul] at z
    have U : j < n := by omega
    have M : n ∉ I := fun v ↦ U.not_ge (H.bound n v).1
    refine ⟨insert n I,by rw [Finset.card_insert_of_notMem M,L],?_,?_⟩
    · intro i d
      rcases Finset.mem_insert.mp d with rfl|f
      · exact ⟨le_rfl,(le_min_iff.mp w).2,by rw [dist_self];positivity⟩
      obtain ⟨b₀,c₀,d₀⟩ := H.bound i f
      exact ⟨b₀.trans y,c₀.trans (half_le_self e.le),
        by linarith only [d₀,X,dist_triangle (critical i c) (critical j c) (critical n c)]⟩
    intro i d l₀ f g
    rcases Finset.mem_insert.mp d with rfl|P
    · rcases Finset.mem_insert.mp f with rfl|E
      · omega
      have := (H.bound _ E).1
      omega
    rcases Finset.mem_insert.mp f with rfl|E
    · exact (Nat.mul_le_mul_left q (show i+1 ≤ j+1 by exact Nat.succ_le_succ (H.bound _ P).1)).trans (by omega)
    exact H.spaced _ P _ E g

end Diameter

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

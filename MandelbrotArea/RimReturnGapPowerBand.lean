module

public import MandelbrotArea.RimReturnGapPowerExit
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
# Comparing the time and slope at the first contact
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

public lemma travel (s : NoShort c i) (l : j ≤ i)
    (h : Backward.Inverse c (critical i c) (critical j c) (i-j) r)
    (p : 0 < β) (q : β ≤ 1) :
    β*r*‖dyn c j‖ ≤ (1+β)^2 * (dist (critical j c) (critical i c)+β*r)*‖dyn c i‖ := by
  obtain ⟨g,H,y⟩ := h
  have X := radius_le (s _ (Nat.sub_le _ _)) H p q
  have E := H.slope origin
  rw [y] at X E
  rw [Visits.chain_rule l,norm_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right X (norm_nonneg _))
  rw [mul_assoc,mul_comm ‖deriv g 0‖,E]

public lemma travel_full (s : NoShort c i) (l : j ≤ i)
    (h : Backward.Inverse c (critical i c) c i r) :
    r*‖dyn c j‖ ≤ 4 * (dist (critical j c) (critical i c)+r)*‖dyn c i‖ := by
  obtain ⟨g,H,y⟩ := h
  have G := Backward.through H (Nat.sub_le i j)
  rw [show i-(i-j)=j by omega] at G
  have U := travel s l ⟨_,G,by rw [comp_apply,y,← critical_eq]⟩ one_pos le_rfl
  norm_num at U
  exact U

namespace Record

public structure Band (c : ℂ) (n m i j : ℕ) (β : ℝ) : Prop where
  pos : 0 < β
  cap : β ≤ 13/25
  long : (m:ℝ) ≤ β*n
  time : (j:ℝ) = (1-β)*n
  lower : (1-β/1000)*‖dyn c n‖ ≤ (1-β)^3*‖dyn c j‖
  upper : ‖dyn c i‖ ≤ ‖dyn c n‖*(1+β/1000)

public theorem band (M : Record c x g k m n L R K T ρ) (h : Exit c g m n i j K L) :
    ∃ β, Band c n m i j β := by
  let β := ((n:ℝ)-j)/n
  have y := M.index
  have d : 0 < (n:ℝ) := by positivity
  have o : (j:ℝ)+m ≤ n := by exact_mod_cast h.gap
  have t : β*n = (n:ℝ)-j := div_mul_cancel₀ _ d.ne'
  have l : (m:ℝ) ≤ β*n := by linarith only [t,o]
  have p : 0 < β :=
    pos_of_mul_pos_left ((show 0 < (m:ℝ) by exact_mod_cast M.depth).trans_le l) d.le
  have u : β ≤ 1 := le_of_mul_le_mul_right (by linarith only [t,Nat.cast_nonneg (α:=ℝ) j]) d
  have e : (j:ℝ) = (1-β)*n := by linarith only [t]
  have a : β^3*dist (critical j c) (critical n c) ≤ β*K*‖dyn c n‖*L^2 := by
    have w : β^3 ≤ β := by
      linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg β),mul_le_mul_of_nonneg_right u p.le]
    linarith only [mul_le_mul_of_nonneg_left h.near p.le,
      mul_le_mul_of_nonneg_right w (dist_nonneg (x:=critical j c) (y:=critical n c))]
  have b := M.ratio l (h.drop.le.trans h.inner.early) h.hit e.le a
  have v := M.distortion h.inner p u l
  exact ⟨β,p,fraction M.positive u (by linarith only [h.slope,v]) b,l,e,b,v⟩

end Record

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

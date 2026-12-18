module

public import MandelbrotArea.RimReturnGapPowerDiaFamily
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
# Successive complementary visits with comparable terminal derivatives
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

public lemma ReturnPair.trans (h : ReturnPair c n i l A) (u : ReturnPair c n l m B)
    (a : 1 ≤ A) (b : 1 ≤ B) : ReturnPair c n i m (A*B) := by
  have x := zero_le_one.trans a
  refine ⟨?_,?_,?_⟩
  · exact u.close.trans (by rw [mul_assoc];exact le_mul_of_one_le_left ((sq_nonneg _).trans u.close) a)
  · exact u.back.trans (by rw [mul_comm A,mul_assoc];exact mul_le_mul_of_nonneg_left h.back (zero_le_one.trans b))
  exact h.forward.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left u.forward x)

public lemma ReturnPair.radius (h : ReturnPair c n i l A) (a : 1 ≤ A) :
    ‖critical l c‖ ≤ A*‖critical n c‖ := by
  by_contra! r
  have x := mul_nonneg (zero_le_one.trans a) (norm_nonneg (critical n c))
  have y := pow_lt_pow_left₀ r x (show (2:ℕ) ≠ 0 by decide)
  rw [mul_pow] at y
  linarith only [y,h.close,mul_le_mul_of_nonneg_right
    (show A ≤ A^2 by nlinarith only [a]) (sq_nonneg ‖critical n c‖)]

public structure Row (c : ℂ) (n i j : ℕ) (A θ : ℝ) (I : Finset ℕ) : Prop where
  paired : ∀ l ∈ I, l < i ∧ i ≤ l+I.card*(j+1) ∧ ReturnPair c n i l A
  next : ∀ l ∈ I, ∃ a ∈ insert i I, ∃ m ≤ j, l+m+1 = a ∧ θ < ‖dyn c (m+1)‖ ∧
    θ*((m:ℝ)+1)^3 < ((a:ℝ)+1)^3*‖dyn c (a+1)‖ ∧
    ∃ R δ : ℝ, ‖critical n c‖ ≤ R ∧ 0 < δ ∧ Arrow c a m R δ

public theorem Row.step (Y : Row c n l j B τ I) (a : 1 ≤ A) (b : 1 ≤ B)
    (y : l+m+1 = i) (p : m ≤ j) (u : θ < ‖dyn c (m+1)‖)
    (w : θ*((m:ℝ)+1)^3 < ((i:ℝ)+1)^3*‖dyn c (i+1)‖)
    (x : ‖critical n c‖ ≤ R) (d : 0 < δ) (z : Arrow c i m R δ) (H : ReturnPair c n i l A) :
    (insert l I).card = I.card+1 ∧ Row c n i j (A*B) (min θ τ) (insert l I) := by
  have D := Finset.card_insert_of_notMem (s:=I) (a:=l)
    (fun h ↦ (Y.paired _ h).1.false)
  refine ⟨D,?_,?_⟩
  · intro r G
    rw [D,Nat.succ_mul]
    rcases Finset.mem_insert.mp G with rfl|V
    · exact ⟨by omega,by omega,H.mono (le_mul_of_one_le_right (zero_le_one.trans a) b)⟩
    obtain ⟨t,q,g⟩ := Y.paired _ V
    exact ⟨by omega,by omega,H.trans g a b⟩
  intro r G
  rcases Finset.mem_insert.mp G with rfl|V
  · exact ⟨i,Finset.mem_insert_self _ _,m,p,y,(min_le_left _ _).trans_lt u,
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_lt w,R,δ,x,d,z⟩
  obtain ⟨r',f,m',e,Q,L,M,W⟩ := Y.next _ V
  exact ⟨r',Finset.mem_insert_of_mem f,m',e,Q,(min_le_right _ _).trans_lt L,
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_lt M,W⟩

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

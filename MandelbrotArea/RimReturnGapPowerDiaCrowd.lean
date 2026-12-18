module

public import MandelbrotArea.RimReturnGapPowerDiaWindows
public import MandelbrotArea.RescaleRetreatCutoff
public import MandelbrotArea.RescaleLabel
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
# A count test on one residue class with terminal derivative comparison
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

@[expose] public def hits (c : ℂ) (n p q : ℕ) (A : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun l ↦ q*(n-l) ≤ n ∧ p ∣ l+1 ∧
    ‖critical l c‖ ≤ A*‖critical n c‖ ∧
    ‖dyn c (l+1)‖ ≤ A*‖dyn c (n+1)‖ ∧ ‖dyn c (n+1)‖ ≤ A*‖dyn c (l+1)‖)

public lemma Row.count (h : Row c n n j A θ I) (a : 1 ≤ A)
    (z : q*(I.card*(j+1)) ≤ n)
    (d : ∀ l, ‖critical l c‖ ≤ A*‖critical n c‖ → p ∣ l+1) :
    I.card ≤ (hits c n p q A).card := by
  classical
  apply Finset.card_le_card
  intro l u
  obtain ⟨t,v,w⟩ := h.paired l u
  rw [hits,Finset.mem_filter,Finset.mem_range]
  exact ⟨t,(Nat.mul_le_mul_left q (by omega : n-l ≤ I.card*(j+1))).trans z,
    d _ (w.radius a),w.radius a,w.back,w.forward⟩

public theorem tagged (s : InfiniteReturns c) (t : Level c p U V)
    (b : 1 ≤ B) (a : 1 ≤ A) :
    ∀ᶠ n in atTop, Shielded c n B →
      ∀ l, ‖critical l c‖ ≤ A*‖critical n c‖ → p ∣ l+1 := by
  obtain ⟨r,y,F⟩ := Rescaling.label_radius s t
  have u := one_pos.trans_le a
  filter_upwards [Span.Retreat.shrinking s b (show 0 < r/(2*A) by positivity)] with n G
  intro h i q
  apply F
  linarith only [q,y,(le_div_iff₀ (by positivity)).mp (G h)]

public theorem crowd (b : 1 ≤ B) (x : 0 < τ) (v : 0 < k) (q m : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ} {p : ℕ} {U V : Set ℂ},
      InfiniteReturns c → Level c p U V → ¬Ample c →
      ∀ᶠ n in atTop, Shielded c n B →
        (1+τ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) →
        m ≤ (hits c n p q A).card := by
  obtain ⟨A,θ,a,_,F⟩ := gain_rows b x v q m
  refine ⟨A,a,?_⟩
  intro c p U V s t y
  filter_upwards [F s y,tagged s t b a] with n Y J
  intro h e
  obtain ⟨j,_,o,I,r,H⟩ := Y h e
  exact r.ge.trans (H.count a (by rwa [r]) (J h))

public theorem crowd_coverage (s : InfiniteReturns c) (t : Level c p U V)
    (b : 1 ≤ B) (x : 0 < τ) (v : 0 < k) (q m : ℕ)
    (h : ∀ A : ℝ, 1 ≤ A → ∃ᶠ n in atTop, Shielded c n B ∧
      (1+τ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) ∧ (hits c n p q A).card < m) :
    Ample c := by
  by_contra u
  obtain ⟨A,a,F⟩ := crowd b x v q m
  obtain ⟨n,⟨y,w,d⟩,G⟩ := ((h A a).and_eventually (F s t u)).exists
  exact d.not_ge (G y w)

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

module

public import MandelbrotArea.RimReturnGapPowerDiaGain
public import MandelbrotArea.RescaleDivides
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
# Uniform sign separation for the postcritical partition at one renormalization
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

open Envelope

public lemma opposite (s : InfiniteReturns c) (h : Level c p U V)
    (a : i < p) (b : j < p)
    (m : x ∈ orbitSet c ∩ tile c p U i) (n : y ∈ orbitSet c ∩ tile c p U j)
    (e : x = -y) : i = 0 ∧ j = 0 := by
  have z : quad c x = quad c y := by rw [e,quad,quad,neg_sq]
  have w := label_step m 1
  have t := label_step n 1
  rw [show point c x 1 = point c y 1 from z] at w
  have l := (label s h w.1).unique ⟨Nat.mod_lt _ h.pos,w.2⟩ ⟨Nat.mod_lt _ h.pos,t.2⟩
  have L := (Nat.ModEq.add_left_cancel' 1 (show 1+i ≡ 1+j [MOD p] from l)).eq_of_lt_of_lt a b
  subst j
  suffices H : i = 0 from ⟨H,H⟩
  by_contra H
  have r : tile c p U i ⊆ (quad c)^[i] '' U := image_mono (fun _ g ↦ g 0)
  have f : x = y := by
    apply tail_inj h.restriction (Nat.pos_of_ne_zero H) a.le (r m.2) (r n.2)
    rw [show p-i=p-i-1+1 by omega,iterate_succ_apply,iterate_succ_apply,z]
  have u : x = 0 := by linear_combination (e + f)/2
  have y₀ : x ∈ tile c p U 0 := by rw [u];exact ⟨_,h.critical,rfl⟩
  exact H ((label s h m.1).unique ⟨a,m.2⟩ ⟨h.pos,y₀⟩)

public lemma separated (s : InfiniteReturns c) (h : Level c p U V) (a : i < p) (b : j < p) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x ∈ orbitSet c ∩ tile c p U i, ∀ y ∈ orbitSet c ∩ tile c p U j,
      (dist x y < r → i = j) ∧ (dist x (-y) < r → i = 0 ∧ j = 0) := by
  obtain ⟨X,x⟩ := (partition s h).1 i a
  obtain ⟨Y,y⟩ := (partition s h).1 j b
  obtain ⟨u,k,L⟩ := (X.prod Y).exists_isMinOn (x.prod y) (f:=fun z : ℂ × ℂ ↦ dist z.1 z.2)
    (continuous_fst.dist continuous_snd).continuousOn
  obtain ⟨v,r,W⟩ := (X.prod Y).exists_isMinOn (x.prod y) (f:=fun z : ℂ × ℂ ↦ dist z.1 (-z.2))
    (continuous_fst.dist continuous_snd.neg).continuousOn
  have P : ∀ᶠ d : ℝ in 𝓝[>] 0, dist u.1 u.2 < d → i = j := by
    by_cases Z : u.1 = u.2
    · exact Eventually.of_forall (fun _ _ ↦ (label s h k.1.1).unique
        ⟨a,k.1.2⟩ ⟨b,by rw [Z];exact k.2.2⟩)
    filter_upwards [(eventually_lt_nhds (dist_pos.mpr Z)).filter_mono nhdsWithin_le_nhds] with d B
    exact fun H ↦ (H.not_ge B.le).elim
  have Q : ∀ᶠ d : ℝ in 𝓝[>] 0, dist v.1 (-v.2) < d → i = 0 ∧ j = 0 := by
    by_cases Z : v.1 = -v.2
    · exact Eventually.of_forall (fun _ _ ↦ opposite s h a b r.1 r.2 Z)
    filter_upwards [(eventually_lt_nhds (dist_pos.mpr Z)).filter_mono nhdsWithin_le_nhds] with d B
    exact fun H ↦ (H.not_ge B.le).elim
  filter_upwards [P,Q] with d A B
  intro x H y G
  exact ⟨fun l ↦ A ((L (show (x,y) ∈ _ from ⟨H,G⟩)).trans_lt l),
    fun l ↦ B ((W (show (x,y) ∈ _ from ⟨H,G⟩)).trans_lt l)⟩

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

module

public import MandelbrotArea.LandingProximity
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
# Locating the preceding visit to the central filled set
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

open Renorm.Envelope
variable {U V : Set ℂ}

public lemma different_label (s : InfiniteReturns c) (t : Level c q U V)
    (h : x ∈ orbitSet c ∩ tile c q U ((n+1)%q)) (i : ℕ) (l : i < n) (a : n < q) :
    x ∉ tile c q U ((i+1)%q) := by
  intro f
  have y := (label s t h.1).unique ⟨Nat.mod_lt _ t.pos,h.2⟩ ⟨Nat.mod_lt _ t.pos,f⟩
  have e : n ≡ i [MOD q] := Nat.ModEq.add_right_cancel' 1 y
  exact (e.eq_of_lt_of_lt a (l.trans a)).symm.not_lt l

namespace Flat
variable (a : Flat c)

public lemma phase (t : Level c q U V) (j : ℤ) :
    ∃ n : ℕ, 0 < n ∧ n ≤ q ∧ a.mark (j-n) ∈ filled ((quad c)^[q]) U ∧
      a.mark (j+1) ∈ orbitSet c ∩ tile c q U ((n+1)%q) := by
  obtain ⟨i,p,v⟩ := tower_closed t (a.post (j-q))
  obtain ⟨n,l,b,u⟩ : ∃ n : ℕ, 0 < n ∧ n ≤ q ∧ (q-n+i)%q = 0 := by
    rcases i.eq_zero_or_pos with rfl|k
    · exact ⟨q,t.pos,le_rfl,by simp⟩
    exact ⟨i,k,p.le,by rw [Nat.sub_add_cancel p.le,Nat.mod_self]⟩
  have w := label_step (x:=a.mark (j-q)) (U:=U) (q:=q) (i:=i) ⟨a.post _,v⟩ (q-n)
  rw [a.action,show j-(q:ℤ)+↑(q-n) = j-n by omega,u] at w
  refine ⟨n,l,b,by rw [← tile_zero];exact w.2,?_⟩
  have z := label_step w (n+1)
  rwa [a.action,show j-(n:ℤ)+↑(n+1:ℕ) = j+1 by omega,add_zero] at z

end Flat

end Landing

end
end MandelbrotArea.Periods.Ramified

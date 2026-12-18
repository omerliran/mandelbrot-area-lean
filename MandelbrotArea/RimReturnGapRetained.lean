module

public import MandelbrotArea.RimReturnGapOrbitSpread
import Ray.Analytic.Log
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
# A uniform lower bound for weights at nearest returns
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

public theorem closest (a : Flat c) (s : InfiniteReturns c) (j : ℤ)
    (z : ∀ h : ℕ, h ≤ m → ‖a.mark (j-m)‖ ≤ ‖a.mark (j-h)‖) (b : 0 < m) :
    ∃ k : ℕ, 0 < k ∧ k ≤ m ∧ a.weight j ≤ 12*price*a.weight (j-k) ∧
      ∀ i : ℕ, 0 < i → i ≤ m →
        dist (a.mark (j-k+1)) (a.mark (j+1)) ≤ dist (a.mark (j-i+1)) (a.mark (j+1)) := by
  obtain ⟨k,u,t⟩ := (Finset.Icc 1 m).exists_min_image
    (fun i : ℕ ↦ dist (a.mark (j-i+1)) (a.mark (j+1)))
    ⟨m,Finset.mem_Icc.mpr ⟨b,le_rfl⟩⟩
  obtain ⟨g,v⟩ := Finset.mem_Icc.mp u
  let d := dist (a.mark (j-k+1)) (a.mark (j+1))
  have p : 0 < d := dist_pos.mpr (fun e ↦ by have := a.distinct s e; omega)
  have L (i : ℕ) (r : 0 < i) (w : i ≤ m) :
      d ≤ dist (a.mark (j-i+1)) (a.mark (j+1)) := t i (Finset.mem_Icc.mpr ⟨r,w⟩)
  refine ⟨k,g,v,?_,L⟩
  have H := orbit_spread a s j z p L g v (Nat.zero_le m) (by omega)
  rw [Nat.cast_zero,sub_zero] at H
  exact le_of_mul_le_mul_right ((mul_comm _ _).le.trans H) p

/-- Every small-radius backward visit forces a return on the same orbit
to an arbitrarily small power scale, retaining a fixed share of weight. -/
public theorem retained (a : Flat c) (s : InfiniteReturns c) (j : ℤ) (p : ℕ)
    (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n R}, ‖a.mark (j-(n:ℕ))‖ ≤ R → R < δ →
      ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ dist (a.mark (j-k+1)) (a.mark (j+1)) < ε*R^p ∧
        a.weight j ≤ 12*price*a.weight (j-k) := by
  obtain ⟨δ,t,h⟩ := rapid a s j p e
  refine ⟨δ,t,?_⟩
  intro n R v r
  obtain ⟨m,b,w,z⟩ := record a j v
  obtain ⟨i,l,u,T⟩ := h w r
  obtain ⟨k,q,y,g,d⟩ := closest a s j (fun _ x ↦ z _ (x.trans b)) (l.trans_le u)
  exact ⟨k,q,y.trans b,(d i l u).trans_lt T,g⟩

public theorem level_retained (a : Flat c) (s : InfiniteReturns c) (p : ℕ) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {q U V R}, Level c q U V → Multiples c q R → R < δ →
      ∃ k : ℕ, 0 < k ∧ k < q ∧ dist (a.mark (1-k)) (a.mark 1) < ε*R^p ∧
        (quad c)^[k] (a.mark (1-k)) = a.mark 1 ∧
        1 ≤ 12*price*‖mulAt c (a.mark (1-k)) k‖ ∧
        ‖mulAt c (a.mark (1-k)) k‖ ≤ 1 := by
  obtain ⟨δ,t,h⟩ := retained a s 0 p e
  refine ⟨min δ ‖a.mark 0‖,lt_min t (a.positive_of _ (a.positive _)),?_⟩
  intro q U V R l f m
  obtain ⟨u,v⟩ := lt_min_iff.mp m
  obtain ⟨n,_,b,g,_⟩ := a.earlier s l f 0 v
  obtain ⟨k,w,y,E,H⟩ := h g u
  rw [zero_add,show 0-(k:ℤ)+1 = 1-k by omega] at E
  have Z := (a.two_sides k).1
  rw [show -(k:ℤ)+1 = 1-k by omega] at Z
  rw [a.peak,a.product (0-k) k,sub_add_cancel,a.peak,mul_one,
    show 0-(k:ℤ)+1 = 1-k by omega] at H
  exact ⟨k,w,y.trans_lt b,E,(a.action (1-k) k).trans (by rw [sub_add_cancel]),H,Z⟩

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

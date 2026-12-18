module

public import MandelbrotArea.LandingPoint
public import MandelbrotArea.RamifiedSynchronization
public import MandelbrotArea.RamifiedDichotomy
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
# Simultaneous conditions on the obstructions when coverage fails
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

/-- The first obstruction has a rival even while the radii of all
branches through the indicated prefix stay nearly unchanged. -/
@[expose] public def Both (c z : ℂ) (n N : ℕ) (ε : ℝ) : Prop :=
  N < n ∧ Pair c z n N ε ∧
    ∀ j ≤ N, reach c z n ≤ Ramified.radius c z n j ∧
      Ramified.radius c z n j ≤ (1+ε)*reach c z n

public theorem together (s : InfiniteReturns c) (h : ¬ Ample c)
    (a : 0 < A) (N : ℕ) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {z}, 0 < n → ‖z‖ < δ → Slow c z n A 12 →
      Both c z n N ε := by
  obtain ⟨r,u,f⟩ := late s h N a (by norm_num : (1:ℝ) ≤ 12) e
  obtain ⟨d,v,t⟩ := synchronized s h N a e
  refine ⟨min r d,lt_min u v,?_⟩
  intro n z l b y
  obtain ⟨x,w⟩ := lt_min_iff.mp b
  have g := f l x y
  have m : N < n := by
    obtain ⟨H,k,p,_⟩ := g
    exact p.trans_le k.le
  refine ⟨m,g,fun j i ↦ ⟨?_,?_⟩⟩
  · rw [← Ramified.radius_zero]
    exact monotone_radius y.1 s.exceptional_mem.2 (Nat.zero_le _) (i.trans_lt m)
  exact (monotone_radius y.1 s.exceptional_mem.2 i m).trans (t m y.1 w y.2.2)

@[expose] public def Synchronized (c : ℂ) (A : ℝ) : Prop :=
  ∀ (N : ℕ) (δ ε : ℝ), 0 < δ → 0 < ε →
    ∃ n z, ‖z‖ < δ ∧ Slow c z n A 12 ∧ Both c z n N ε

public theorem Supply.synchronized (d : Supply c A) (s : InfiniteReturns c) (h : ¬ Ample c)
    (a : 0 < A) : Synchronized c A := by
  intro N δ ε k e
  obtain ⟨r,t,f⟩ := together s h a N e
  obtain ⟨n,l,z,x,u⟩ := d (min δ r) (lt_min k t)
  obtain ⟨v,w⟩ := lt_min_iff.mp x
  exact ⟨n,z,v,u,f l w u⟩

public theorem all_passages (s : InfiniteReturns c) (h : ¬ Ample c)
    (a : 0 < A) (N : ℕ) (e : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ {k q}, Previous c k q (2*size c q) → size c q < r →
      A*‖dyn c k‖ < ‖dyn c q‖ ∨ ∃ z, ‖z‖ ≤ 6*10^60*size c q ∧
        Slow c z (q-k) (24*10^60*A) 12 ∧ Both c z (q-k) N ε := by
  obtain ⟨δ,d,b⟩ := together s h (by positivity : 0 < 24*10^60*A) N e
  refine ⟨δ/(6*10^60),by positivity,?_⟩
  intro k q w l
  refine or_iff_not_imp_left.mpr fun t ↦ ?_
  obtain ⟨_,z,x,f,u,v⟩ := w.bridge s
  have j := (div_le_iff₀ (norm_pos_iff.mpr (s.nonzero k))).mpr (le_of_not_gt t)
  have g : Slow c z (q-k) (24*10^60*A) 12 :=
    ⟨f,u,v.trans (mul_le_mul_of_nonneg_left j (by positivity))⟩
  refine ⟨z,x,g,b (Nat.sub_pos_of_lt w.lt) (x.trans_lt ?_) g⟩
  linarith only [(lt_div_iff₀ (by norm_num : (0:ℝ) < 6*10^60)).mp l]

end Landing

end
end MandelbrotArea.Periods.Ramified

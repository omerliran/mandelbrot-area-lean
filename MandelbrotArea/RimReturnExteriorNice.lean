module

public import MandelbrotArea.RimReturnExteriorBand
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
# A round inner and outer bound for a nice neighborhood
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

namespace Exterior
open Expansion Envelope Rescaling.Span
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

@[expose] public def hull (c : ℂ) (r : ℝ) :=
  ⋃ n : ℕ, connectedComponentIn (reach c r n) 0

public lemma hull_open (c : ℂ) (r : ℝ) : IsOpen (hull c r) :=
  isOpen_iUnion fun n ↦ (reach_open c r n).connectedComponentIn

public lemma hull_ball (c : ℂ) (p : 0 < r) : ball (0:ℂ) r ⊆ hull c r :=
  ((convex_ball (0:ℂ) r).isPreconnected.subset_connectedComponentIn (mem_ball_self p)
    (reach_ball c r 0)).trans (subset_iUnion (fun n ↦ connectedComponentIn (reach c r n) 0) 0)

public lemma hull_preconnected (c : ℂ) (p : 0 < r) : IsPreconnected (hull c r) :=
  isPreconnected_iUnion ⟨0,mem_iInter.mpr fun n ↦
    mem_connectedComponentIn (reach_ball c r n (mem_ball_self p))⟩
    (fun _ ↦ isPreconnected_connectedComponentIn)

public lemma hull_inside (a : x ∈ closure (hull c r)) (v : x ∈ reach c r n) :
    x ∈ hull c r := by
  obtain ⟨δ,p,y⟩ := Metric.isOpen_iff.mp (reach_open _ _ _) x v
  obtain ⟨z,h,t⟩ := Metric.mem_closure_iff.mp a δ p
  obtain ⟨j,m⟩ := mem_iUnion.mp h
  have g := connectedComponentIn_mono 0 (reach_mono c r (le_max_left j n)) m
  apply mem_iUnion.mpr
  refine ⟨max j n,?_⟩
  rw [connectedComponentIn_eq g]
  exact (convex_ball x δ).isPreconnected.subset_connectedComponentIn
    (mem_ball.mpr (by rw [dist_comm];exact t)) (y.trans (reach_mono _ _ (le_max_right _ _)))
    (mem_ball_self p)

public lemma hull_pull (t : IsPreconnected S) (m : (S ∩ hull c r).Nonempty)
    (h : MapsTo ((quad c)^[k]) S (hull c r)) : S ⊆ hull c r := by
  apply t.subset_of_closure_inter_subset (hull_open _ _) m
  intro x u
  obtain ⟨n,v⟩ := mem_iUnion.mp (h u.2)
  obtain ⟨j,p,a⟩ := connectedComponentIn_subset _ _ v
  exact hull_inside u.1 (n:=n+k) ⟨j+k,by omega,by rw [iterate_add_apply];exact a⟩

public structure Nice (c : ℂ) (r : ℝ) (U : Set ℂ) : Prop where
  pos : 0 < r
  opened : IsOpen U
  connected : IsPreconnected U
  inner : ball 0 r ⊆ U
  outer : U ⊆ ball 0 (2*r)
  pull : ∀ {S : Set ℂ} {k : ℕ}, IsPreconnected S → (S ∩ U).Nonempty →
    MapsTo ((quad c)^[k]) S U → S ⊆ U

public theorem Extended.nice (a : Extended c r) (p : 0 < r) : Nice c r (hull c r) := by
  refine ⟨p,hull_open _ _,hull_preconnected _ p,hull_ball _ p,?_,fun t m h ↦ hull_pull t m h⟩
  apply iUnion_subset
  intro n
  exact a.band p isPreconnected_connectedComponentIn
    (mem_connectedComponentIn (reach_ball c r n (mem_ball_self p))) (mem_ball_self p)
    (connectedComponentIn_subset _ _)

public theorem extended (a : 1 ≤ K) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ R : ℝ, W ≤ R → ∃ L : ℝ, 6000 ≤ L ∧
      ∀ {c : ℂ} {n : ℕ}, 0 < n → Scale c n ‖critical n c‖ K →
        Contacts.Deep c n L → Extended c (R*‖critical n c‖) ∧
          Nice c (R*‖critical n c‖) (hull c (R*‖critical n c‖)) := by
  obtain ⟨W,b,w⟩ := uniform a (by norm_num : (1:ℝ) ≤ 100)
  refine ⟨W,b,fun R h ↦ ?_⟩
  obtain ⟨L,p,d⟩ := w _ h
  refine ⟨L,p,?_⟩
  intro c n l s e
  have v : Extended c (R*‖critical n c‖) := by
    intro z k t u
    rw [← mul_assoc]
    exact d l s e t u
  exact ⟨v,v.nice (mul_pos (zero_lt_one.trans_le (b.trans h)) (norm_pos_iff.mpr s.nz))⟩

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

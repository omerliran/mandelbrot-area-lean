module

public import MandelbrotArea.RimReturnPlaneOrderedAccount
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Bookkeeping for cuts viewed from another target
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
namespace Exchange
open Exterior.Sweep
variable {V A₁ A₂ W₀ : Set ℂ} {h₀ ξ₀ L₀ d₀ M₀ : ℝ} {o : ℂ}
open Punctured
variable {r₁ : ι → ℝ} {U₁ : ι → Set ℂ}
variable {Γ : ℝ → ℝ}
namespace Duration
variable {K₀ L₁ : ℝ} {s₀ : ℂ} {τ₁ : ι → ℕ} {G₀ Y₀ : ι → ℂ → ℂ}
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Reach
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
public lemma account.zero (c y x u : ℂ) (n : ℕ) (R α : ℝ) :
    account c y x u n R α 0 0 :=
  ⟨∅,fun _ _ ↦ 0,fun _ ↦ 0,fun _ m ↦ (Finset.notMem_empty _ m).elim,by simp⟩

public lemma account.skip (h : account c y x u n R α i B) :
    account c y x u n R α (i+1) B := by
  obtain ⟨I,G,V,f,q⟩ := h
  exact ⟨I,G,V,fun j m ↦ ⟨Nat.lt_succ_of_lt (f j m).1,(f j m).2⟩,q⟩

public lemma account.add (h : account c y x u n R α i B) (l : i < n)
    (e : Offset c y x u n R α (n-i) g v) (d : C ≤ 256*Univalent.Punctured.loss v) :
    account c y x u n R α (i+1) (B+C) := by
  obtain ⟨I,G,V,t,q⟩ := h
  have a : n-i ∉ I := fun m ↦ by have := (t _ m).1;omega
  let F := fun j ↦ if j=n-i then g else G j
  let U := fun j ↦ if j=n-i then v else V j
  have A (j) (m : j ∈ I) : F j = G j ∧ U j = V j := by
    have w : j ≠ n-i := fun z ↦ a (z ▸ m)
    exact ⟨ite_eq_right w,ite_eq_right w⟩
  refine ⟨insert (n-i) I,F,U,?_,?_⟩
  · intro j k
    rcases Finset.mem_insert.mp k with rfl|m
    · rw [show F (n-i) = g from ite_eq_left rfl,show U (n-i) = v from ite_eq_left rfl]
      exact ⟨by omega,e⟩
    rw [(A j m).1,(A j m).2]
    exact ⟨Nat.lt_succ_of_lt (t j m).1,(t j m).2⟩
  rw [Finset.sum_insert a,show U (n-i) = v from ite_eq_left rfl,mul_add,add_comm B]
  apply add_le_add d
  convert q using 2
  exact Finset.sum_congr rfl fun j m ↦ by rw [(A j m).2]

public theorem account_step (s : Segment c y z k n A R) (p : 0 < R)
    (a : 0 < α) (b : dist x y ≤ 2*R) (l : i < n)
    (m : ∀ i < n, α*‖critical k c‖ ≤ ‖(quad c)^[i] z‖)
    (h : BranchAt c y R i f g) (u : g 0 = (quad c)^[n-i] z)
    (r : account c y x (critical k c) n R α i B) (o : B ≤ 1/100)
    (d : 1024*R ≤ ‖deriv f 0‖+2048*R*B) :
    ∃ C f g, account c y x (critical k c) n R α (i+1) C ∧ BranchAt c y R i f g ∧
      g 0 = (quad c)^[n-i] z ∧ 1024*R ≤ ‖deriv f 0‖+2048*R*C ∧ c ∉ g '' Renorm.disk := by
  by_cases j : c ∈ g '' Renorm.disk
  · obtain ⟨v,k,q⟩ := j
    have e := s.price l h u k q
    have H : 1000*R ≤ ‖deriv f 0‖ := by linarith only [p,d,mul_le_mul_of_nonneg_left o p.le]
    obtain ⟨G,V,X,W⟩ := offset p a b H m h e
    obtain ⟨φ,F⟩ := trim (by linarith only [e.rim] : 1/2 ≤ ‖v‖) (mem_ball_zero_iff.mp k)
    refine ⟨_,_,_,r.add l X W,h.cut F,by rw [comp_apply,F.zero,u],?_,h.misses F k q⟩
    unfold Univalent.Punctured.loss
    linarith only [d,F.deriv_loss h.target h.bound h.base]
  exact ⟨_,_,_,r.skip,h,u,d,j⟩

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

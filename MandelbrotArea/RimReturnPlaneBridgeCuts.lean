module

public import MandelbrotArea.RimReturnPlaneBridgeIndependent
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
# A common bound on the derivative lost to all cuts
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
open Continuation Duo
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

/-- Every cut so far has been charged to a distinct time. -/
@[expose] public def Cuts (c x u : ℂ) (n : ℕ) (W : Set ℂ) (δ C : ℝ) (m : ℕ) (D : ℝ) :=
  ∃ (I : Finset ℕ) (G : ℕ → ℂ → ℂ) (V : ℕ → ℂ),
    (∀ i ∈ I, n-i < m ∧ Mark c x u n W δ i (G i) (V i)) ∧
      D ≤ C*∑ i ∈ I, Univalent.Punctured.loss (V i)

public lemma Cuts.zero (c x u : ℂ) (n : ℕ) (W : Set ℂ) (δ K : ℝ) :
    Cuts c x u n W δ K 0 0 :=
  ⟨∅,fun _ _ ↦ 0,fun _ ↦ 0,fun _ m ↦ (Finset.notMem_empty _ m).elim,by simp⟩

public lemma Cuts.skip (h : Cuts c x u n W δ K i B) :
    Cuts c x u n W δ K (i+1) B := by
  obtain ⟨I,G,V,f,q⟩ := h
  exact ⟨I,G,V,fun j m ↦ ⟨Nat.lt_succ_of_lt (f j m).1,(f j m).2⟩,q⟩

public lemma Cuts.add (h : Cuts c x u n W δ K i B) (l : i < n)
    (e : Mark c x u n W δ (n-i) g v) (d : C ≤ K*Univalent.Punctured.loss v) :
    Cuts c x u n W δ K (i+1) (B+C) := by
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


public theorem total_cuts (b : 1 ≤ B) (a : 0 < δ) (e : 0 < ε) (p : 0 < K) (N : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c x : ℂ} {k n i : ℕ} {R D : ℝ} {W : Set ℂ},
      InfiniteReturns c → Shielded c k B → 0 < R → W ⊆ ball 0 R →
      (∀ i : ℕ, critical i c ∈ W → After c k A i) →
      (visits c x W n).card ≤ N →
      Cuts c x (critical k c) n W δ K i D → D ≤ ε := by
  let d := ε/(K*((N:ℝ)+1))
  obtain ⟨A,r,L⟩ := independent b a (by unfold d; positivity : 0 < d)
  refine ⟨A,r,?_⟩
  rintro c x k n i R D W s h v w l y ⟨I,G,V,g,X⟩
  obtain ⟨F,H⟩ := (sparse_returns y
    (I:=I) (fun i w ↦ ⟨(g i w).2.pos,(g i w).2.bound⟩)).paint
  have t (u : Fin (N+1)) :
      ∑ i ∈ I with F i = u, Univalent.Punctured.loss (V i) ≤ d := by
    apply L (G:=G) s h v w l (fun _ z ↦ (g _ (Finset.mem_filter.mp z).1).2)
    intro i e j d q
    obtain ⟨m₁,m₂⟩ := Finset.mem_filter.mp e
    obtain ⟨l₁,l₂⟩ := Finset.mem_filter.mp d
    have Y := H i m₁ j l₁ q.ne (m₂.trans l₂.symm)
    rwa [Nat.sub_eq_zero_of_le q.le,zero_add] at Y
  rw [← Finset.sum_fiberwise I F (fun i ↦ Univalent.Punctured.loss (V i))] at X
  apply (X.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun i _ ↦ t i)) p.le)).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one]
  unfold d
  field_simp
  linarith

end Bridge
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

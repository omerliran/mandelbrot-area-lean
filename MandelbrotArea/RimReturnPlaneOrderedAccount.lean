module

public import MandelbrotArea.RimReturnPlaneOrderedFuture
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
# Estimating the sum of the cuts with one test point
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

/-- A finite account of displaced marks through the first m steps
of the inverse construction. -/
@[expose] public def account (c y x u : ℂ) (n : ℕ) (R α : ℝ) (m : ℕ) (D : ℝ) :=
  ∃ (I : Finset ℕ) (G : ℕ → ℂ → ℂ) (V : ℕ → ℂ),
    (∀ i ∈ I, n-i < m ∧ Offset c y x u n R α i (G i) (V i)) ∧
      D ≤ 256*∑ i ∈ I, Univalent.Punctured.loss (V i)

/-- Positive visits strictly before the first hit of zero, with
a finite time horizon. -/
@[expose] public def look (c y x : ℂ) (n : ℕ) (R : ℝ) :=
  (Finset.range n).filter fun q ↦ 0 < q ∧ future c y x R q

public lemma forward_sparse {I : Finset ℕ} (d : (look c y x n R).card ≤ N)
    (h : ∀ i ∈ I, 0 < i ∧ i ≤ n) : sparse (future c y x R) I N := by
  intro J g u
  let i := J.min' u
  let K := neighbors (future c y x R) J i
  have a (j) (w : j ∈ K) : i < j ∧ j ≤ n := by
    obtain ⟨m,b,_⟩ := Finset.mem_filter.mp w
    exact ⟨lt_of_le_of_ne (J.min'_le _ m) b,(h _ (g m)).2⟩
  let f (j : ℕ) := j-i
  have e : Set.InjOn f ↑K := by
    intro j m l r q
    have := a j m
    have := a l r
    unfold f at q
    omega
  refine ⟨i,J.min'_mem u,?_⟩
  apply le_trans _ d
  change K.card ≤ _
  rw [← Finset.card_image_of_injOn e]
  apply Finset.card_le_card
  intro t l
  obtain ⟨j,w,rfl⟩ := Finset.mem_image.mp l
  have k := a j w
  have i₀ := (h _ (g (J.min'_mem u))).1
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by unfold f;omega),by unfold f;omega,?_⟩
  have v := (Finset.mem_filter.mp w).2.2
  rw [Nat.sub_eq_zero_of_le k.1.le,zero_add] at v
  exact v

public theorem account_bound (b : 1 ≤ B) (a : 0 < α) (N : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c y x : ℂ} {k n m : ℕ} {R D : ℝ},
      InfiniteReturns c → Shielded c k B → 0 < R → 1024*R ≤ ‖y‖ →
      (∀ i : ℕ, critical i c ∈ ball y (1024*R) → After c k A i) →
      (look c y x n R).card ≤ N →
      account c y x (critical k c) n R α m D → D ≤ 1/100 := by
  let ε : ℝ := 1/(25600*((N:ℝ)+1))
  obtain ⟨A,r,L⟩ := disjoint_future b a (by unfold ε;positivity : 0 < ε)
  refine ⟨A,r,?_⟩
  rintro c y x k n m R D s h v p l d ⟨I,G,V,g,X⟩
  obtain ⟨F,H⟩ := (forward_sparse (I:=I) d
    (fun i w ↦ ⟨(g i w).2.pos,(g i w).2.bound⟩)).paint
  have t (w : Fin (N+1)) :
      ∑ i ∈ I with F i = w, Univalent.Punctured.loss (V i) ≤ ε := by
    apply L (G:=G) s h v p l (fun _ z ↦ (g _ (Finset.mem_filter.mp z).1).2)
    intro i e j d q
    obtain ⟨m₁,m₂⟩ := Finset.mem_filter.mp e
    obtain ⟨l₁,l₂⟩ := Finset.mem_filter.mp d
    have Y := H i m₁ j l₁ q.ne (m₂.trans l₂.symm)
    rwa [Nat.sub_eq_zero_of_le q.le,zero_add] at Y
  rw [← Finset.sum_fiberwise I F (fun i ↦ Univalent.Punctured.loss (V i))] at X
  apply (X.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun i _ ↦ t i)) (by norm_num : (0:ℝ) ≤ 256))).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one]
  unfold ε
  field_simp
  norm_num

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

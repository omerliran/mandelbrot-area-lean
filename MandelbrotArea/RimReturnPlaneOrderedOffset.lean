module

public import MandelbrotArea.RimReturnPlaneOrderedDisplaced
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
# Placing marks over an arbitrary nearby target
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

/-- An inverse mark placed over a freely chosen point x.
We count times in forward order, so index i has inverse depth n-i. -/
public structure Offset (c y x u : ℂ) (n : ℕ) (R α : ℝ) (i : ℕ)
    (g : ℂ → ℂ) (v : ℂ) : Prop where
  pos : 0 < i
  bound : i ≤ n
  branch : ∃ G f, BranchAt c y R (n-i) f G ∧ g '' Renorm.disk ⊆ G '' Renorm.disk
  analytic : AnalyticOnNhd ℂ g Renorm.disk
  over : (quad c)^[n-i] (g 0) = x
  mark : g v = c
  inside : ‖v‖ < 1
  away : (α^2/2)*‖u‖^2 ≤ dist (g 0) c

public lemma Offset.post (h : Offset c y x u n R α i g v) :
    critical (n-i) c ∈ ball y (1024*R) := by
  obtain ⟨_,_,b,t⟩ := h.branch
  rw [critical_eq]
  exact b.inside (t ⟨v,mem_ball_zero_iff.mpr h.inside,h.mark⟩)

public lemma Offset.omit (h : Offset c y x u n R α i g v)
    (e : Offset c y x u n R α j f w) (a : i < j)
    (k : ¬((quad c)^[j-i] x ∈ ball y (1024*R) ∧
      ∀ m < j-i, (quad c)^[m] x ≠ 0)) :
    f 0 ∉ g '' Renorm.disk := by
  obtain ⟨_,_,b,t⟩ := h.branch
  intro m
  have l := b.inside (t m)
  rw [show n-i=(j-i)+(n-j) by have := e.bound;omega,iterate_add_apply,e.over] at l
  refine k ⟨l,?_⟩
  intro r q
  have u : r+(n-j) < n-i := by have := e.bound;omega
  have w := b.omitted (t m) u
  rwa [iterate_add_apply,e.over] at w

public theorem offset (p : 0 < R) (a : 0 < α) (b : dist x y ≤ 2*R)
    (d : 1000*R ≤ ‖deriv f 0‖)
    (m : ∀ i < n, α*‖critical k c‖ ≤ ‖(quad c)^[i] z‖)
    (h : BranchAt c y R i f g) (t : Encounter c y z n R i g v) :
    ∃ G V, Offset c y x (critical k c) n R α (n-i) G V ∧
      Univalent.Punctured.loss v ≤ 256*Univalent.Punctured.loss V := by
  have q : ball (0:ℂ) (1/64) ⊆ Renorm.disk := ball_subset_ball (by norm_num)
  obtain ⟨w,l,j⟩ := koebe_quarter' (h.target.ana.mono q) (h.target.inj.mono q)
    (show x-y ∈ ball (f 0) (1/64*‖deriv f 0‖/4) from by
      rw [h.base,mem_ball_zero_iff,← dist_eq_norm]
      linarith only [d,b,p])
  have r := mem_ball_zero_iff.mp l
  have e := mem_ball_zero_iff.mp (q l)
  have u := mem_ball_zero_iff.mp t.inside
  have l₀ := t.time
  refine ⟨g ∘ mobius w,mobius w v,?_,displaced_loss r u⟩
  refine ⟨by omega,by omega,?_,(h.source.shifted e).ana,?_,?_,norm_mobius_lt_one e u,?_⟩
  · refine ⟨g,f,by rwa [show n-(n-i)=i by omega],?_⟩
    rintro _ ⟨z,m,rfl⟩
    exact ⟨_,mapsTo_mobius e m,rfl⟩
  · rw [show n-(n-i)=i by omega,comp_apply,mobius_zero,h.solves _ (q l),j,add_sub_cancel]
  · rw [comp_apply,mobius_mobius e u,t.hits]
  · have W := displaced_size h.source t.inside (by linarith only [t.rim]) r
    rw [t.hits] at W
    rw [comp_apply,mobius_zero]
    linarith only [W,mark_lower t a m]

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

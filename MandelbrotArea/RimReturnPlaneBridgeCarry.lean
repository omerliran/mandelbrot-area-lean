module

public import MandelbrotArea.RimReturnPlaneBridgePrepare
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
# Keeping the auxiliary point accessible at every inverse step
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

namespace Ready
variable (T₁ : Ready c x z χ W u n R τ ε δ)
include T₁

public lemma remove {D : ℝ} (h : Track c χ R i φ g) (l : i < n)
    (m : g 0 = (quad c)^[n-i] z)
    (a : Cuts c x u n W δ ((8/(1-τ))^2) i D)
    (b : 1 ≤ ‖deriv φ 0‖+2*D) :
    ∃ F G C, Track c χ R i F G ∧ G 0 = (quad c)^[n-i] z ∧
      Cuts c x u n W δ ((8/(1-τ))^2) (i+1) C ∧
      1 ≤ ‖deriv F 0‖+2*C ∧ c ∉ G '' Renorm.disk := by
  by_cases Q : c ∈ g '' Renorm.disk
  · obtain ⟨w,p,w'⟩ := T₁.reach h.unit (by linarith only [b,T₁.total a])
    have j := T₁.separate l h m Q
    obtain ⟨v,q,t⟩ := Q
    have d : 1/2 ≤ ‖v‖ := by
      by_contra! H
      have Y := j v (H.le.trans T₁.half)
      rw [t,dist_self] at Y
      exact Y.not_ge (mul_nonneg T₁.positive.le (sq_nonneg _))
    have W₁ := p.trans_lt T₁.margin
    have V₁ := mem_ball_zero_iff.mp q
    have X : Mark c x u n W δ (n-i) (g ∘ mobius w) (mobius w v) := by
      have L : (g ∘ mobius w) '' Renorm.disk ⊆ g '' Renorm.disk := by
        rintro _ ⟨a,m,rfl⟩
        exact ⟨_,mapsTo_mobius W₁ m,rfl⟩
      refine ⟨by omega,by omega,h.branch.source.shifted W₁,?_,?_,?_,
        norm_mobius_lt_one W₁ V₁,?_,?_,?_⟩
      · rw [show n-(n-i)=i by omega]
        intro z Z y Y E
        obtain ⟨a,r,rfl⟩ := L Z
        obtain ⟨b,s,rfl⟩ := L Y
        rw [h.branch.solves _ r,h.branch.solves _ s] at E
        exact congrArg g (h.branch.target.inj r s (add_left_cancel E))
      · rw [show n-(n-i)=i by omega,comp_apply,mobius_zero,
          h.solves (mem_ball_zero_iff.mpr W₁),w']
      · rw [comp_apply,mobius_mobius W₁ V₁,t]
      · rw [comp_apply,mobius_zero]
        exact (j w p).le
      · rw [show n-(n-i)=i by omega]
        exact fun _ m ↦ h.over T₁.region (L m)
      rw [show n-(n-i)=i by omega]
      exact fun _ m _ r ↦ h.branch.omitted (L m) r
    obtain ⟨ψ,H⟩ := trim d V₁
    exact ⟨_,_,_,h.cut H,by rw [comp_apply,H.zero,m],
      a.add l X (change_cost p T₁.margin V₁),by linarith only [h.cut_price H,b],
      h.branch.misses H q t⟩
  exact ⟨_,_,_,h,m,a.skip,b,Q⟩

public lemma carry (a : Univalent.Sheet χ) (p : 0 < R) (v : W ⊆ ball 0 R)
    (j : (quad c)^[n] z = χ 0) (l : i ≤ n) :
    ∃ φ g D, Track c χ R i φ g ∧ g 0 = (quad c)^[n-i] z ∧
      Cuts c x u n W δ ((8/(1-τ))^2) i D ∧ 1 ≤ ‖deriv φ 0‖+2*D := by
  induction i with
  | zero =>
    exact ⟨id,χ,0,Track.start c a p (fun _ m ↦ v (T₁.region m)),
      by rw [Nat.sub_zero,j],Cuts.zero ..,by simp⟩
  | succ i ih =>
    obtain ⟨φ,g,D,H,M,b,u⟩ := ih (by omega)
    obtain ⟨F,G,C,f,m,A,d,o⟩ := T₁.remove H l M b u
    obtain ⟨Y,h,r⟩ := f.up (z:=(quad c)^[n-(i+1)] z) o (by
      rw [m,show n-i=n-(i+1)+1 by omega,iterate_succ_apply'])
    exact ⟨_,Y,C,h,r,A,d⟩

end Ready

end Bridge
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

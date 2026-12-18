module

public import MandelbrotArea.RimReturnSlopes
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
# Aligning marked branches before and after an inverse step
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

/-- Two inverse parametrizations sharing a single marked value agree. -/
public lemma align (a : Chart c R i f g) (b : AnalyticOnNhd ℂ G disk)
    (e : ∀ z ∈ disk, (quad c)^[i] (G z) = f z) (m : v ∈ disk)
    (j : G v = g v) : EqOn G g disk := by
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq b a.source.ana
    (convex_ball _ _).isPreconnected m
  have y : G v ∈ g '' disk := ⟨v,m,j.symm⟩
  filter_upwards [(b _ m).continuousAt.eventually (a.source_open.mem_nhds y),
    isOpen_ball.mem_nhds m] with z p k
  obtain ⟨w,h,t⟩ := p
  have q : w = z := a.target.inj h k (by rw [← a.solves _ h,t,e _ k])
  exact t.symm.trans (congrArg g q)

public lemma alignment (a : Chart c d i (linear d) g) (p : 0 < d)
    (b : Hidden c i (g 0) d) : c ∉ g '' disk := by
  obtain ⟨G,h,j,k⟩ := b
  have y : AnalyticOnNhd ℂ (G ∘ linear d) disk :=
    fun z m ↦ (h _ (maps p m)).comp (a.target.ana _ m)
  have H := align a y (fun _ m ↦ (k _ (maps p m)).1) origin (by
    rw [comp_apply,a.base,j])
  rintro ⟨v,m,e⟩
  exact (k _ (maps p m)).2 ((H m).trans e)

/-- Retaining the coordinate exactly avoids new derivative losses. -/
public lemma lift_point (a : Chart c R i f g) (h : c ∉ g '' disk)
    (m : v ∈ disk) (e : g v = quad c x) :
    ∃ G, Chart c R (i+1) f G ∧ G v = x ∧ quad c (G 0) = g 0 := by
  obtain ⟨G,b,k⟩ := a.lift h (isPreconnected_singleton (x:=x))
    (fun z d ↦ by rw [mem_singleton_iff.mp d];exact ⟨v,m,e⟩)
  obtain ⟨w,l,q⟩ := k rfl
  have t : w = v := a.target.inj l m (by
    rw [← b.solves _ l,q,iterate_succ_apply,← e,a.solves _ m])
  subst w
  have A : AnalyticOnNhd ℂ (quad c ∘ G) disk :=
    fun _ j ↦ ((Envelope.entire c 1).analyticAt _).comp (b.source.ana _ j)
  have H := align a A (fun z d ↦ by
    rw [comp_apply,← iterate_succ_apply,b.solves _ d]) m (by rw [comp_apply,q,e])
  exact ⟨G,b,q,H origin⟩

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified

module

public import MandelbrotArea.MultiplierDescent
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# An unmarked inverse chart at a period drop

Although the marked cycle splits, its parameter is a single analytic
function of the long multiplier, with the stated first derivative.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {a : ↑centers} {c p : ℂ} {m k d : ℕ} {G φ Y A : ℂ → ℂ}

public structure LongMultiplier (a : ↑centers) (c p : ℂ) (m k d : ℕ) (A : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ A 0
  zero : A 0 = 1
  slope : deriv A 0 = rate c p m k d
  left : ∀ᶠ x in 𝓝 (c,p), quotient m k x = 0 → A (x.1-c) = mulAt x.1 x.2 (index a+1)
  right : ∀ᶠ z in 𝓝 0, ∃ y : ℂ, cycleSystem (index a) (c+z,y) = (0,A z)

public structure AtRoot (a : ↑centers) (c p : ℂ) (F : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ F 1
  value : F 1 = c
  left : ∀ᶠ x in 𝓝 (c,p), x ∈ graph (inverseBranch a) → F (mulAt x.1 x.2 (index a+1)) = x.1
  right : ∀ᶠ z in 𝓝 1, ∃ y : ℂ, cycleSystem (index a) (F z,y) = (0,z)

namespace Parametrizes

variable (h : Parametrizes a c p m k G) (s : Coordinate G c p d φ Y)
include h s

public theorem multiplier : ∃ A, LongMultiplier a c p m k d A := by
  obtain ⟨L,b,l⟩ := h.expansion s
  have w : OnCycle c (index a) d Y (liftedWeight a G Y) := ⟨h.along s⟩
  obtain ⟨A,t,z,e,v⟩ := b.descend w
  refine ⟨A,t,z,e.trans l,?_,?_⟩
  · have j : ∀ᶠ y in 𝓝 p, A (G y-c) = mulAt (G y) y (index a+1) := by
      filter_upwards [s.left,s.forth.eventually s.normal,s.forth.eventually v] with y ly ey vy
      rw [ly] at ey
      rw [liftedWeight,ly] at vy
      rw [← vy,ey,add_sub_cancel_left]
    have l : Tendsto Prod.snd (𝓝 (c,p)) (𝓝 p) := continuousAt_snd
    filter_upwards [h.unique,l.eventually j] with x u y hz
    rw [u hz] at y
    exact y
  · choose r hr using fun z : ℂ ↦ IsAlgClosed.exists_pow_nat_eq z s.pos
    have l := root_limit s.pos hr
    filter_upwards [l.eventually w.along,l.eventually v] with z hz vz
    rw [hr] at hz vz
    exact ⟨Y (r z),Prod.ext (sub_eq_zero.mpr ((state _ _ _).1.trans hz.1))
      (hz.2.trans vz.symm)⟩

public theorem inverse : ∃ F, AtRoot a c p F ∧ deriv F 1 * rate c p m k d = 1 := by
  obtain ⟨A,u⟩ := h.multiplier s
  obtain ⟨g,b,w,t,z⟩ := scalar u.analytic u.zero (u.slope ▸ h.regular_rate s)
  have j : Tendsto g (𝓝 1) (𝓝 0) := w ▸ b.continuousAt
  have v := b.differentiableAt.hasDerivAt.comp_of_eq 0
    u.analytic.differentiableAt.hasDerivAt u.zero.symm
  have e := v.unique ((hasDerivAt_id' 0).congr_of_eventuallyEq t)
  refine ⟨fun x ↦ c+g x,⟨analyticAt_const.add b,by simp [w],?_,?_⟩,?_⟩
  · have f : Tendsto (fun x : ℂ × ℂ ↦ x.1-c) (𝓝 (c,p)) (𝓝 0) := by
      simpa using (continuousAt_fst (p:=(c,p))).tendsto.sub (tendsto_const_nhds (x:=c))
    filter_upwards [u.left,f.eventually t] with x hx tx hx'
    rw [← hx (quotient_zero h.divides (graph_exact _ hx') h.positive h.shorter),tx,
      add_sub_cancel]
  · filter_upwards [j.eventually u.right,z] with x hx gx
    rw [gx] at hx
    exact hx
  · rw [(b.differentiableAt.hasDerivAt.const_add c).deriv,← u.slope]
    exact e

end Parametrizes

end NeutralCycle

end
end MandelbrotArea.Periods

module

public import MandelbrotArea.RamifiedSingle
public import MandelbrotArea.DerivativeCoverage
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
# A coverage test that uses only the unramified final part of an inverse orbit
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

public lemma Single.meets (s : Single a R q b f) (r : c ∉ attracting)
    (k : 64*dist c a ≤ R) (p : 0 < R) (w : f c = (quad c)^[b+1] z)
    (j : comparable c z (q+1+b) B) (y : ‖mulAt c z (q+1+b)‖ ≤ A) :
    ∃ H : ↑components, (central H).val = a ∧ period H = q+1 ∧
      b < period H ∧ Meets c H A B := by
  obtain ⟨H,u,v⟩ := Sublevel.exact_center (s.first p)
  have m : c-a ≠ 0 := by rw [← u]; exact apart r H
  have e : a+(c-a) = c := by abel
  obtain ⟨g,h,t,l⟩ := s.construct m (by rwa [dist_eq_norm] at k) (by rwa [e])
  refine ⟨H,u,v,by rw [v]; exact s.short p,?_⟩
  unfold Meets
  rw [u,v]
  exact ⟨b,s.short p,g,h,l,by rwa [t],by rwa [t]⟩

@[expose] public def Contact (c z : ℂ) (n : ℕ) :=
  ∃ (a : ℂ) (R : ℝ) (q b : ℕ) (f : ℂ → ℂ), q+1+b = n ∧
    0 < R ∧ 64*dist c a ≤ R ∧ Single a R q b f ∧ f c = (quad c)^[b+1] z

@[expose] public def Slow (c z : ℂ) (n : ℕ) (A B : ℝ) :=
  (quad c)^[n] z = 0 ∧ comparable c z n B ∧ ‖mulAt c z n‖ ≤ A

public theorem criterion (r : c ∉ attracting) (α : 0 < A) (β : 1 ≤ B)
    (m : ∃ᶠ n in atTop, ∃ z, Slow c z n A B ∧ Contact c z n) : Ample c := by
  apply coverage r α β
  intro N
  obtain ⟨n,l,z,⟨_,j,y⟩,a,R,q,b,f,rfl,p,k,s,w⟩ :=
    frequently_atTop.mp m (2*N)
  obtain ⟨H,_,v,h,t⟩ := s.meets r k p w j y
  exact ⟨H,by omega,t⟩

end
end MandelbrotArea.Periods.Ramified

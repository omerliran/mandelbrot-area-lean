module

public import MandelbrotArea.MarkedJoinBasic
public import MandelbrotArea.MarkedJoinSkipsBasic
public import MandelbrotArea.MarkedJoinSplice
import MandelbrotArea.PrimaryLiftSame

/-!
# Joining representatives avoiding one fixed slit

The marked homotopies fix the common endpoint, so it suffices to check
that this one point misses both the retained marks and the slit.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {M S : Set ℂ} {γ η : C(I,ℂ)}

public theorem Skips.splice (v : Skips M S γ) (w : Skips M S η) (q : γ 1 = η 0)
    (k : γ 1 ∉ M) (l : γ 1 ∉ S) : Skips M S (Windows.splice γ η q) := by
  obtain ⟨ρ,a,r⟩ := v
  obtain ⟨τ,b,t⟩ := w
  have e : ρ 1 = τ 0 := a.one.trans (q.trans b.zero.symm)
  exact ⟨Windows.splice ρ τ e,a.splice b q e k,splice_avoids r t e (a.one.symm ▸ l)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows

module

public import MandelbrotArea.SewClockBasic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Rebracketing three paths through unmarked seams
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Path.Homotopy

variable {M : Set ℂ} {γ η ρ : C(I,ℂ)}

public theorem ClearArc.assoc (g : ClearArc M γ) (h : ClearArc M η) (d : ClearArc M ρ)
    (p : γ 1 = η 0) (q : η 1 = ρ 0) (a : γ 1 ∉ M) (b : η 1 ∉ M) :
    Same M (splice (splice γ η p) ρ ((splice_one p).trans q))
      (splice γ (splice η ρ q) (p.trans (splice_zero q).symm)) := by
  have left := (g.join h p a).join d ((splice_one p).trans q) (by rwa [splice_one])
  have right := g.join (h.join d q b) (p.trans (splice_zero q).symm) a
  let clock : C(I,I) :=
    ⟨fun t => ⟨transAssocReparamAux t, transAssocReparamAux_mem_I t⟩,
      continuous_transAssocReparamAux.subtype_mk _⟩
  refine Same.symm (right.reparam left clock (Subtype.ext transAssocReparamAux_zero)
    (Subtype.ext transAssocReparamAux_one) ?_)
  let u : Path (γ 0) (γ 1) := ⟨γ, rfl, rfl⟩
  let v : Path (γ 1) (η 1) := ⟨η, p.symm, rfl⟩
  let w : Path (η 1) (ρ 1) := ⟨ρ, q.symm, rfl⟩
  intro t
  exact congrArg (fun l : Path (γ 0) (ρ 1) => l t) (trans_assoc_reparam u v w)

end MandelbrotArea.Periods.Renorm.Coverage.Surface

module

public import MandelbrotArea.IslandLocalBasic

/-!
# Local inverse branches and openness of a disk projection
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {K U : Set ℂ} {P : ℂ → ℂ} {z : ℂ}

public theorem Projection.around (q : Projection U P) (o : IsOpen U) (i : z ∈ disk) :
    ∃ V, IsOpen V ∧ P z ∈ V ∧ ∃ G, Branch P V G ∧ G (P z) = z := by
  obtain ⟨r, pos, sub⟩ := Metric.isOpen_iff.mp o (P z) (q.into i)
  have m : P z ∈ ball (P z) r := mem_ball_self pos
  let _ := (convex_ball (P z) r).contractibleSpace ⟨_, m⟩
  exact ⟨_, isOpen_ball, m,
    q.sections isOpen_ball (by unfold IsSimplyConnected; infer_instance) sub i m⟩

public theorem Projection.open_at (q : Projection U P) (o : IsOpen U)
    (i : z ∈ disk) (k : K ∈ 𝓝 z) : P '' K ∈ 𝓝 (P z) := by
  obtain ⟨V, op, m, G, d, e⟩ := q.around o i
  have h : K ∈ 𝓝 (G (P z)) := by rwa [e]
  filter_upwards [op.mem_nhds m, (d.analytic _ m).continuousAt h] with w hw hk
  exact ⟨G w, hk, d.right w hw⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface

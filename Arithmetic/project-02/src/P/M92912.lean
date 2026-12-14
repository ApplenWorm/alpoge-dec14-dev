import P.M14249

namespace w439130.v240138.w692647
open w563048.V
open scoped Classical

theorem w549205 (h : w186932) : w692647.System := by
  intro K L _ _ _ _ _ _ W hW f hf x u hu hD s hs
  obtain ⟨w085426, hb⟩ := (h.basic K L W hW).2.2.2.2 x
  obtain ⟨l1, -, w166225, w285968, -⟩ := h.w868155 K L W hW f hf _ w085426
  obtain ⟨φ, m, mU, tr⟩ : ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ w404988 W x ∧ Transcendental K φ :=
    ((w404988 W x).mem_or_inv_mem f).elim (fun a => ⟨f, .inl rfl, a, hf⟩) fun a =>
      ⟨f⁻¹, .inr rfl, a, fun b => hf (IsAlgebraic.inv_iff.1 b)⟩
  obtain ⟨G, g1, g2⟩ := h.finite K L W hW φ tr
  have l := l1 φ m mU
  have cl : w163803 W.toSubring φ ≤ v807956 W f (w404988 W x) := fun z hz =>
    (l z).2 ⟨1, Subring.one_mem _, map_one _, by rwa [one_mul]⟩
  have gc : gen W.toSubring {φ} ≤ w163803 W.toSubring φ := fun z hz =>
    w832222.2 (isIntegral_algebraMap (x := (⟨z, hz⟩ : gen W.toSubring {φ})))
  have cg : w163803 W.toSubring φ ≤ gen W.toSubring ((insert φ G : Finset L) : Set L) := fun z hz => by
    have := g2 z hz
    clear hz
    induction this using Submodule.span_induction with
    | mem y hy => exact w551681 (by simp [Finset.mem_coe.1 hy])
    | zero => exact Subring.zero_mem _
    | add y z _ _ a b => exact Subring.add_mem _ a b
    | smul a y _ b => exact Subring.mul_mem _ (w095858 le_rfl (by simp) a.2) b
  refine w678541.w215121 (R := W.toSubring) hu (fun z hz => (hb z).2.1.1 (w166225 hz)) hD (insert φ G)
    (le_trans (w199476.2 ⟨fun a ha => gc (w394308 ha), fun z hz => ?_⟩) cl) (fun z hz => ?_) s hs
  · rcases Finset.mem_insert.1 hz with rfl | hz
    exacts [gc (w551681 rfl), g1 hz]
  · obtain ⟨σ, a, b, c⟩ := (l z).1 hz
    exact ⟨σ, cg a, fun e => by simp [e] at b, w285968 σ (cl a) b, cg c⟩

end w439130.v240138.w692647

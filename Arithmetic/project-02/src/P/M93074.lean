import P.M30599
import P.M70310
import P.M25901

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w494574.w911996

open w439130.w705092 w439130.w705092.w541206 w439130.w705092.w494574
open w517778 w047737

theorem w002551 : w970251 := by
  intro w436464 w158682 w632470 F _ _ g n A χ hg hA hχ
  obtain ⟨C, Φ, w553929, hCe, w177481, w742565, hΦ, hCA, -⟩ := w436464.cells.w513182 F g A hg hA
  let κ : C.ring →ₐ[F] A := AlgHom.codRestrict ((Φ.symm : F⸨X⸩ →ₐ[F] F⸨X⸩).comp C.ring.val) A (fun x => by
    have hx : (x : F⸨X⸩) ∈ A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) := by rw [hCA]; exact x.2
    obtain ⟨a, ha, hax⟩ := Subalgebra.mem_map.1 hx
    change Φ.symm x ∈ A
    rw [← hax]
    simpa using ha)
  have w454955 : ∀ a : A, Φ a.1 ∈ C.ring := fun a => by
    rw [← hCA]
    exact Subalgebra.mem_map.2 ⟨a.1, a.2, rfl⟩
  have hκ : ∀ a : A, κ ⟨Φ a.1, w454955 a⟩ = a := fun a => Subtype.ext (by simp [κ])
  choose p hp w710571 using fun i => (w158682 F g C w553929).1 ((χ i).comp κ)
  have w333295 : ∀ i (a : A), χ i a = v080867 (p i) (Φ a) := fun i a => by
    rw [← w710571 i ⟨Φ a.1, w454955 a⟩, AlgHom.comp_apply, hκ]
  have w369842 : Function.Injective p := by
    intro i j hij
    refine hχ (AlgHom.ext fun a => ?_)
    rw [w333295, w333295, hij]
  refine ⟨⟨C, p⟩, ⟨⟨w553929, hCe, w177481, rfl⟩, w553929, hp⟩, ?_, fun w hw => ?_, ?_⟩
  · intro L _ _ ρ
    refine ⟨fun _ => ⟨(w742565 L ρ).1 ⟨(), by simp⟩, fun i j hij => w369842 ?_⟩, fun _ => ⟨(), by simp⟩⟩
    funext k
    exact ρ.injective (congrFun hij k)
  · exact w341273 w436464 w158682 χ hg hA C Φ w553929 hΦ hCA p hp w333295 w hw
  · intro E _ _ D Ψ μ v hD hiso hμ hb
    exact w695948 w436464 w158682 χ C Φ w553929 hΦ hCA p hp w333295 D Ψ μ v hD hiso hμ hb

end w439130.w705092.w494574.w911996

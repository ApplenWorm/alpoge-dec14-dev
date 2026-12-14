import P.M36065
import P.M85140

noncomputable section

namespace w439130.w902588.w281130

open Module
open scoped NNReal Classical

theorem w750855 : w176460 := by
  intro w385405 hH w047883 L Ω F _ _ _ _ _ _ t hB X b S M hM q
  let s := S.v259673.filter fun β => q (S.d β.1) ∧ q (S.d (S.w224517 β).1)
  have w415444 : ∀ β ∈ s, S.w224517 β ∈ s := fun β hβ => Finset.mem_filter.mpr
    ⟨S.w093545.mpr (Finset.mem_filter.mp hβ).1, by rw [S.w460929]; exact (Finset.mem_filter.mp hβ).2.symm⟩
  obtain ⟨E, hs, e1, -⟩ := w939607 S.w224517 s w415444 (fun β _ => S.w460929 β)
    (fun β h => S.w842525.mp (Finset.mem_filter.mp h).1) (fun _ => True) fun _ _ => .inl trivial
  have hE : S.w469873 E := fun β hβ => ⟨(Finset.mem_filter.mp (hs hβ)).1, (e1 β (hs hβ)).mp hβ⟩
  have hq : ∀ β ∈ S.v259673, β ∈ E ∨ S.w224517 β ∈ E ↔ q (S.d β.1) ∧ q (S.d (S.w224517 β).1) := fun β hβ =>
    ⟨fun h => (Finset.mem_filter.mp (h.elim (fun h => hs h) fun h => S.w460929 β ▸ w415444 _ (hs h))).2,
      fun h => or_iff_not_imp_right.mpr (e1 β (Finset.mem_filter.mpr ⟨hβ, h⟩)).mpr⟩
  have H := hH L Ω F t hB X b S M hM
  choose! c c0 c1 using fun β hβ => (H β hβ).1
  obtain ⟨S', M', e, new, h', R, hm⟩ := w385405 L Ω F t hB X b S M hM E c hE fun β hβ =>
    (H β (hE β hβ).1).2.1 _ (c0 β (hE β hβ).1) (c1 β (hE β hβ).1)
  have w755921 : ∀ β ∈ E, M.w628215 b.1 β (M'.v (new β)) := fun β hβ =>
    ⟨c β, c0 β (hE β hβ).1, c1 β (hE β hβ).1, hm β hβ⟩
  refine ⟨E, S', M', e, new, hE, hq, h', R, fun j hj h i' => ?_⟩
  obtain ⟨π, ρ, h1, h2⟩ := w047883 L Ω F t hB X b S M hM j hj h
  rcases R.all i' with ⟨i, rfl⟩ | ⟨β, hβ, rfl⟩
  · exact ⟨e.ι (π i), fun f => by rw [e.v, e.v, (h1 i).2]⟩
  have n1 := (hE β hβ).1
  have w570428 : ρ β ∈ S.v259673 := S.w842525.mpr fun h => S.w842525.mp n1 (ρ.injective ((h2 β).2.1.trans h))
  rcases (hq _ w570428).mpr (by
    rw [← (h2 β).2.1, (h2 _).1, (h2 _).1, (h1 _).1, (h1 _).1]
    exact (hq β n1).mp (.inl hβ)) with h3 | h3
  · exact ⟨_, (h2 β).2.2 n1 _ _ (w755921 β hβ) (w755921 _ h3)⟩
  · exact ⟨_, (h2 β).2.2 n1 _ _ (w755921 β hβ) (S.w460929 (ρ β) ▸ (H _ (hE _ h3).1).2.2.2 _ (w755921 _ h3))⟩

end w439130.w902588.w281130

import P.M84505
import P.M67620

namespace w439130.v240138.w692647
open w563048.V IsLocalRing w749911
open scoped Classical

theorem w620932 (h : w494207) : w692647.w760012 := by
  intro K L _ _ _ _ _ _ W hW m x y d C hxy hg hd hC
  have g : w502388 := h.tow502388
  obtain ⟨Q, inj, rfl, rfl⟩ : ∃ Q : Fin (m + 1) → v921748 K L, Function.Injective Q ∧ Q 0 = x ∧ (fun j => Q j.succ) = y :=
    ⟨Fin.cons x y, Fin.cons_injective_iff.2 hxy, rfl, rfl⟩
  obtain ⟨f₀, w366876, s₀⟩ := w986700 g hW inj (by omega)
  obtain ⟨f, ν, st, ht⟩ := w440322 g hW w366876 s₀
  obtain ⟨⟨o, -⟩, -, p, -, r⟩ := h.w223723 K L W hW f _ Q ν ht 0
  obtain ⟨e1, e2⟩ := h.w594559 K L (Q 0) (w243281 (Q 0) f)
  obtain ⟨J, w513829⟩ := e1.1 o
  choose! z w617143 w020316 w209388 using h.w611764 K L W hW f _ Q ν ht 0 J w513829
  have ins := fun k hk => h.w672849 K L W hW f _ Q ν ht 0 J w513829 k _ (w617143 k hk) (w209388 k hk)
  have e : v807956 W f (w404988 W (Q 0)) = w989473 ν 0 := (ν.centre 0).symm
  obtain ⟨n, w, q, w247127, w187560, w087246, sys⟩ := h.w640424 K L W hW f ν.tr (Q 0) (w243281 (Q 0) f)
    (fun c => by simp [c, v921748.v121985] at o) (fun a ha => by rw [e] at ha ⊢; exact (r a ha).2.1)
    ((Finset.Icc (2 * w236986 K L) (4 * w236986 K L + 1)).image fun k => z k * w243281 (Q 0) f ^ k) fun a ha => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
      rw [e]; exact (ins k (Finset.mem_Icc.1 hk).1).1
  rw [e] at w187560
  obtain ⟨η, w305028, w449444, w512593, w550086, w173977⟩ := h.w342192 K L W hW f _ Q ν ht 0 st (by omega) d C hd hC
  have le := (h.w868155 K L W hW f ν.tr _ ((h.basic K L W hW).2.2.2.2 (Q 0)).1).2.2.1
  rw [e] at le
  refine ⟨⟨n, w243281 (Q 0) f, w, q, z⟩, ⟨o, fun i => ((p _).1 (w187560 i)).2 _ e, sys, fun k hk => ⟨w617143 k hk.1,
    w247127 (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 hk)), ?_⟩⟩,
    ⟨fun i => (r _ (w187560 i)).1, w087246, fun k hk j => (ins k hk.1).2 _⟩, η, ?_, ?_,
    h.w951444 K L W hW f _ Q ν ht st d C hd hC η (w916034 ?_ w305028) w449444⟩
  · have := (e2 J w513829 (z k)).2.1 k (by simpa using w459524.1 (w617143 k hk.1) (Q 0))
    rw [zpow_natCast, w020316 k hk.1] at this
    exact this.symm
  · rwa [Fin.sum_univ_succ, add_sub_assoc, add_sub_cancel_left] at w305028
  · have : d (w243281 (Q 0) f) = d f := by simp
    dsimp only
    rw [this]
    exact v093008 w512593 (le w550086) (le w173977)
  · exact nsmul_le_nsmul_right (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)) _

end w439130.v240138.w692647

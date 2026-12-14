import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

namespace w184532

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem v317138 {X : v827334 L K} {b : Fin (X.M + 1)} {n : ℕ} {z : Fin n → K}
    (hgen : ∀ w ∈ X.w667821 b, KaehlerDifferential.D L K w ∈
      Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i))) :
    Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i)) = ⊤ := by
  set N := Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i))
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation L K, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  obtain ⟨a, s, ha, hs, -, rfl⟩ := w997823 X b w
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv]
  exact N.add_mem (N.smul_mem _ (N.smul_mem _ (hgen s hs))) (N.smul_mem _ (hgen a ha))

end w184532

theorem w184532 : w891841 := by
  intro hdiff hgen L K _ _ _ _ X n b q z w592256 hmax w477261
  obtain ⟨τ, hτ⟩ := w592256
  obtain ⟨w193538, w512329⟩ := (hdiff L K n).1 τ hτ.1
  have hli : LinearIndependent K (fun i => KaehlerDifferential.D L K (τ i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have h := congrArg (w193538 a).liftKaehlerDifferential hc
    simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, w512329] using h
  obtain ⟨w288625⟩ : Nonempty (Module.Basis (Fin n) K Ω[K⁄L]) :=
    ⟨Module.Basis.mk hli ((hdiff L K n).2.1 τ hτ).1.ge⟩
  have hc : ∀ w ∈ X.w667821 b, ∃ c : Fin n → K, (∀ i, c i ∈ X.w461946 b q) ∧
      KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i) :=
    fun w hw => hgen L K X n b q z hmax w477261 w (w784135 q hw)
  have htop := w184532.v317138 (b := b) (z := z) fun w hw => by
    obtain ⟨c, -, h⟩ := hc w hw
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have w462271 : LinearIndependent K (fun i => KaehlerDifferential.D L K (z i)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge
      (Module.finrank_eq_card_basis w288625).symm
  obtain ⟨w007793, hbz⟩ : ∃ w007793 : Module.Basis (Fin n) K Ω[K⁄L],
      ∀ i, w007793 i = KaehlerDifferential.D L K (z i) :=
    ⟨Module.Basis.mk w462271 htop.ge, fun i => Module.Basis.mk_apply w462271 htop.ge i⟩
  obtain ⟨D, hD⟩ : ∃ D : Fin n → Derivation L K K,
      ∀ a w, D a w = w007793.coord a (KaehlerDifferential.D L K w) :=
    ⟨fun a => (w007793.coord a).compDer (KaehlerDifferential.D L K), fun _ _ => rfl⟩
  have hDz : ∀ a i, D a (z i) = if a = i then 1 else 0 := by
    intro a i
    rw [hD, ← hbz, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  have w639332 : ∀ w ∈ X.w667821 b, ∀ i, D i w ∈ X.w461946 b q := by
    intro w hw i
    obtain ⟨c, w672386, h⟩ := hc w hw
    rw [hD, h, map_sum]
    simp_rw [map_smul, ← hD, hDz]
    simpa using w672386 i
  refine ⟨D, ⟨hDz, fun w => ?_⟩, ?_⟩
  · refine (w007793.sum_repr (KaehlerDifferential.D L K w)).symm.trans
      (Finset.sum_congr rfl fun i _ => ?_)
    rw [hbz, hD, Module.Basis.coord_apply]
  · rintro p hpq i w ⟨s, hs, w221939⟩
    have hs0 := w475423 hs
    have key : D i w = (s : K)⁻¹ * (D i ((s : K) * w) - w * D i (s : K)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    have hw : w ∈ v807956 p := ⟨s, hs, w221939⟩
    rw [key]
    exact w918562.1 ((v807956 p).mul_mem (w085385 hs) ((v807956 p).sub_mem
      (w727194 hpq (w639332 _ w221939 i))
      ((v807956 p).mul_mem hw (w727194 hpq (w639332 _ s.2 i)))))

end w439130.w633140

import P.M42263

noncomputable section

namespace w439130.w285463



namespace w401690
open w705092 KaehlerDifferential IntermediateField
open scoped LaurentSeries

theorem w458831 {F : Type} [Field F] (C : w285463 F) (hc : w158171)
    (j : C.field →ₐ[F] F⸨X⸩) (t : C.field) (ht : (j t).order = 1) : Transcendental F t := by
  intro halg
  obtain ⟨c, hc'⟩ := hc F C t halg
  have hC : algebraMap F F⸨X⸩ c = HahnSeries.C c := by simp [HahnSeries.algebraMap_apply']
  rw [← hc', AlgHom.commutes, hC, HahnSeries.order_C] at ht
  exact zero_ne_one ht

theorem w346957 {F : Type} [Field F] [NumberField F] (C : w285463 F) (g : w486896)
    (t : C.field) (ht : Transcendental F t) : w903725 F t := by
  have hw := (g.words' F C).1.1
  have : FiniteDimensional F⟮t⟯ C.field := (g.w572472 F C.field hw).1 t ht
  have : CharZero F⟮t⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮t⟯).injective
  exact ⟨ht, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩

theorem v044035 (g : w486896) (w871141 : w899582) (mp : w374779) (w857491 : w177257)
    (w603763 : w654802) : w312011 := by
  intro F _ _ C m
  have hw := (g.words' F C).1
  refine ⟨fun x => ?_, fun t ht => ?_⟩
  · obtain ⟨j, hj⟩ := (g.w532696 F C).1 x
    obtain ⟨t, ht⟩ := hj.1
    exact ⟨t, ((w603763 F C x j hj).1 t).2 ht, w458831 C g.w088202 j t ht⟩
  have hsep := w346957 C g t ht
  have hp := w857491 F C.field hw.1 t m hsep
  refine ⟨hp.1, fun σ s s' t' hm he => ?_⟩
  obtain ⟨d, hd⟩ := ((g.w572472 F C.field hw.1).2.2 t hsep).2 (D F C.field t')
  have w462571 : v440608 F m (D F C.field t') = d ^ m • v440608 F m (D F C.field t) := by
    have h2 := hp.2 fun _ => d
    rw [Fin.prod_const] at h2
    rw [← h2, ← hd]
    rfl
  rw [w462571, smul_smul] at he
  have hs : s = s' * d ^ m := hp.1.1 he
  rw [mp F C σ m s t, mp F C σ m s' t', hs, w871141 F C.field hw σ m t t' s' d hm ht hd.symm]

end w401690

theorem w401690 : w546440 := w401690.v044035

end w439130.w285463

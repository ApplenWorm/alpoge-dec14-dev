import P.M17190

noncomputable section

open Set Topology

namespace w439130.w705092.v262492
open w772194 (v506607 w142498)

section w174105
variable {X E E' S I I' : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace S] [TopologicalSpace I] [TopologicalSpace I']

private theorem w309546 {q : E → S} {y : X → S} (hy : Continuous y) {x : X}
    (h : IsEvenlyCovered q (y x) I) :
    IsEvenlyCovered (fun z : {z : X × E // y z.1 = q z.2} => z.1.1) x I := by
  obtain ⟨hI, U, hxU, hU, w908310, H, hH⟩ := h
  have hmem : ∀ z : (fun z : {z : X × E // y z.1 = q z.2} => z.1.1) ⁻¹' (y ⁻¹' U), z.1.1.2 ∈ q ⁻¹' U :=
    fun z => by
      have h1 : y z.1.1.1 ∈ U := z.2
      rw [mem_preimage, ← z.1.2]
      exact h1
  have w266882 : ∀ w : (y ⁻¹' U) × I, y w.1.1 = q (H.symm (⟨y w.1.1, w.1.2⟩, w.2)).1 := fun w => by
    rw [← hH, H.apply_symm_apply]
  refine ⟨hI, y ⁻¹' U, hxU, hU.preimage hy,
    hU.preimage (hy.comp (continuous_fst.comp continuous_subtype_val)), ?_⟩
  refine ⟨?_, ?_⟩
  · exact
      { toFun z := (⟨z.1.1.1, z.2⟩, (H ⟨z.1.1.2, hmem z⟩).2)
        invFun w := ⟨⟨(w.1.1, (H.symm (⟨y w.1.1, w.1.2⟩, w.2)).1), w266882 w⟩, w.1.2⟩
        left_inv z := by
          have he : ((⟨y z.1.1.1, z.2⟩, (H ⟨z.1.1.2, hmem z⟩).2) : U × I) = H ⟨z.1.1.2, hmem z⟩ :=
            Prod.ext (Subtype.ext ((hH _).trans z.1.2.symm).symm) rfl
          apply Subtype.ext; apply Subtype.ext
          simp only [he, Homeomorph.symm_apply_apply]
        right_inv w := by
          have he : (⟨(H.symm (⟨y w.1.1, w.1.2⟩, w.2)).1, hmem ⟨⟨(w.1.1, (H.symm (⟨y w.1.1, w.1.2⟩, w.2)).1), w266882 w⟩,
              w.1.2⟩⟩ : q ⁻¹' U) = H.symm (⟨y w.1.1, w.1.2⟩, w.2) := rfl
          simp only [he, Homeomorph.apply_symm_apply]
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  · intro; rfl

private theorem w532535 {q : E → S} {q' : E' → S} {s : S}
    (h : IsEvenlyCovered q s I) (h' : IsEvenlyCovered q' s I') :
    IsEvenlyCovered (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) s (I × I') := by
  obtain ⟨hI, U, hsU, hU, w908310, H, hH⟩ := h
  obtain ⟨hI', U', w866917, hU', w759440, H', w837062⟩ := h'
  have hopen : IsOpen ((fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U')) := by
    have : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U') =
        (fun p : {p : E × E' // q p.1 = q' p.2} => p.1.1) ⁻¹' (q ⁻¹' U) ∩
          (fun p : {p : E × E' // q p.1 = q' p.2} => p.1.2) ⁻¹' (q' ⁻¹' U') := by
      ext p
      simp only [mem_preimage, mem_inter_iff, p.2]
    rw [this]
    exact (w908310.preimage (by fun_prop)).inter (w759440.preimage (by fun_prop))
  have w455385 : ∀ p : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U'), p.1.1.2 ∈ q' ⁻¹' U' :=
    fun p => by
      have h1 : q p.1.1.1 ∈ U ∩ U' := p.2
      rw [mem_preimage, ← p.1.2]
      exact h1.2
  have hq : ∀ w : (U ∩ U' : Set S) × (I × I'), q (H.symm (⟨w.1.1, w.1.2.1⟩, w.2.1)).1 = w.1.1 := fun w => by
    rw [← hH, H.apply_symm_apply]
  have hq' : ∀ w : (U ∩ U' : Set S) × (I × I'), q' (H'.symm (⟨w.1.1, w.1.2.2⟩, w.2.2)).1 = w.1.1 := fun w => by
    rw [← w837062, H'.apply_symm_apply]
  have hc : Continuous fun p : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U') =>
      (⟨p.1.1.1, p.2.1⟩ : q ⁻¹' U) := by fun_prop
  have hc' : Continuous fun p : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U') =>
      (⟨p.1.1.2, w455385 p⟩ : q' ⁻¹' U') := by fun_prop
  have w173639 : Continuous fun p : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U') => q p.1.1.1 := by
    exact (continuous_subtype_val.comp (H.continuous.comp hc).fst).congr fun p => hH _
  refine ⟨inferInstance, U ∩ U', ⟨hsU, w866917⟩, hU.inter hU', hopen, ?_⟩
  refine ⟨?_, ?_⟩
  · exact
      { toFun p := (⟨q p.1.1.1, p.2⟩, ((H ⟨p.1.1.1, p.2.1⟩).2, (H' ⟨p.1.1.2, w455385 p⟩).2))
        invFun w := ⟨⟨((H.symm (⟨w.1.1, w.1.2.1⟩, w.2.1)).1, (H'.symm (⟨w.1.1, w.1.2.2⟩, w.2.2)).1),
          (hq w).trans (hq' w).symm⟩, by
            show q (H.symm (⟨w.1.1, w.1.2.1⟩, w.2.1)).1 ∈ U ∩ U'
            rw [hq w]; exact w.1.2⟩
        left_inv p := by
          have he : ((⟨q p.1.1.1, p.2.1⟩, (H ⟨p.1.1.1, p.2.1⟩).2) : U × I) = H ⟨p.1.1.1, p.2.1⟩ :=
            Prod.ext (Subtype.ext (hH ⟨p.1.1.1, p.2.1⟩).symm) rfl
          have w681963 : ((⟨q p.1.1.1, p.2.2⟩, (H' ⟨p.1.1.2, w455385 p⟩).2) : U' × I') = H' ⟨p.1.1.2, w455385 p⟩ :=
            Prod.ext (Subtype.ext ((w837062 _).trans p.1.2.symm).symm) rfl
          apply Subtype.ext; apply Subtype.ext
          simp only [he, w681963, Homeomorph.symm_apply_apply]
        right_inv w := by
          refine Prod.ext (Subtype.ext (hq w)) ?_
          have h1 := congrArg Prod.snd (H.apply_symm_apply (⟨w.1.1, w.1.2.1⟩, w.2.1))
          have h2 := congrArg Prod.snd (H'.apply_symm_apply (⟨w.1.1, w.1.2.2⟩, w.2.2))
          exact Prod.ext h1 h2
        continuous_toFun :=
          (w173639.subtype_mk _).prodMk ((H.continuous.comp hc).snd.prodMk (H'.continuous.comp hc').snd)
        continuous_invFun := by fun_prop }
  · intro; rfl

end w174105

section w421863
variable {X : Type} [TopologicalSpace X] {n d : ℕ}

private def w882919 (E E' : w179078 d) : w179078 d where
  E := {p : E.E × E'.E // E.q p.1 = E'.q p.2}
  q p := E.q p.1.1
  deg := E.deg * E'.deg
  deg_pos := Nat.mul_pos E.deg_pos E'.deg_pos
  covering y hy := (w532535 (E.covering y hy) (E'.covering y hy)).to_isEvenlyCovered_preimage
  card y hy := by
    have himage : Subtype.val '' ((fun p : {p : E.E × E'.E // E.q p.1 = E'.q p.2} => E.q p.1.1) ⁻¹' {y}) =
        (E.q ⁻¹' {y}) ×ˢ (E'.q ⁻¹' {y}) := by
      ext p
      constructor
      · rintro ⟨p, hp, rfl⟩
        simp only [mem_preimage, mem_singleton_iff] at hp
        exact ⟨hp, show E'.q p.1.2 = y from p.2.symm.trans hp⟩
      · rintro ⟨hp, hp'⟩
        simp only [mem_preimage, mem_singleton_iff] at hp hp'
        exact ⟨⟨p, hp.trans hp'.symm⟩, hp, rfl⟩
    rw [← Subtype.val_injective.encard_image, himage, encard_prod, E.card y hy, E'.card y hy]
    push_cast
    rfl

private theorem w819709 (U : w166840 X n) {y : X → v506607 (d + 2)} (hy : U.w919787 y) (E : w179078 (d + 2)) :
    U.v372544 (E.proj y) E.deg := by
  refine ⟨fun x _ => (w309546 hy.1 (E.covering (y x) (hy.2.1 x).1)).to_isEvenlyCovered_preimage,
    fun x _ => ?_⟩
  have hinj : InjOn (fun z : E.Over y => z.1.2) (E.proj y ⁻¹' {x}) := by
    intro z hz w hw h
    simp only [mem_preimage, mem_singleton_iff, w179078.proj] at hz hw
    exact Subtype.ext (Prod.ext (hz.trans hw.symm) h)
  have himage : (fun z : E.Over y => z.1.2) '' (E.proj y ⁻¹' {x}) = E.q ⁻¹' {y x} := by
    ext e
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp only [mem_preimage, mem_singleton_iff, w179078.proj] at hz ⊢
      rw [← z.2, hz]
    · intro he
      exact ⟨⟨(x, e), (mem_singleton_iff.1 he).symm⟩, rfl, rfl⟩
  rw [← hinj.encard_image, himage, E.card _ (hy.2.1 x).1]

private theorem w000170 (w245098 : w110100) (U : w166840 X n) (hU : U.w169128) {ι : Type*} (s : Finset ι)
    (B : ι → X → ℝ) (h : ∀ i ∈ s, U.w026923 (B i)) : U.w026923 (∑ i ∈ s, B i) := by
  classical
  obtain ⟨-, -, -, -, -, w579418, -, w081924, -⟩ := w245098 n X U hU
  induction s using Finset.induction_on with
  | empty => simpa using w579418
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact w081924 _ _ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem w695366 (w245098 : w110100) (U : w166840 X n) (hU : U.w169128) {f g : X → ℂ}
    (hf : U.w418478 f) (hg : U.w418478 g) : U.w418478 fun x => f x - g x := by
  obtain ⟨w724196, w633072, heq, -⟩ := w245098 n X U hU
  have hc : U.w418478 fun _ => (-1 : ℂ) := heq _ _ (w724196 (MvPolynomial.C (-1))) fun x _ => by simp
  exact heq _ _ (w633072 _ _ hf (w633072 _ _ hc hg).2).1 fun x _ => by simp [sub_eq_add_neg]

private theorem w584023 {U : w166840 X n} {y : X → v506607 (d + 2)} (hy : U.w919787 y) (x : X) : 0 < w142498 (y x) := by
  have h1 : ‖y x 1‖ ^ 2 ≤ w142498 (y x) :=
    Finset.single_le_sum (f := fun i => ‖y x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ 1)
  rw [(hy.2.1 x).2.2, norm_one, one_pow] at h1
  linarith

private theorem w455822 {U : w166840 X n} {y : X → v506607 (d + 2)} (hy : U.w919787 y) : U.w026923 (v034202 y) :=
  ⟨d + 2, fun i x => y x i, hy.2.2, fun x _ => ⟨w584023 hy x, rfl⟩⟩

private theorem w676174 (w245098 : w110100) {U : w166840 X n} (hU : U.w169128) {y : X → v506607 (d + 2)}
    (hy : U.w919787 y) {i j : Fin (d + 2)} (hij : i ≠ j) :
    U.w026923 fun x => Real.log (‖y x i - y x j‖ ^ 2) := by
  refine ⟨1, fun _ x => y x i - y x j, fun _ => w695366 w245098 U hU (hy.2.2 i) (hy.2.2 j), fun x _ => ?_⟩
  have hsq : w705092.v728589 (fun (_ : Fin 1) x => y x i - y x j) x = ‖y x i - y x j‖ ^ 2 := by
    simp [w705092.v728589, w142498]
  rw [hsq]
  exact ⟨pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ((hy.2.1 x).1.ne hij))) 2, rfl⟩

private theorem w533090 {U : w166840 X n} {y : X → v506607 (d + 2)} (hy : U.w919787 y) (x : X)
    {i j : Fin (d + 2)} (hij : i ≠ j) : 0 ≤ v034202 y x - Real.log (‖y x i - y x j‖ ^ 2) + Real.log 2 := by
  have hN := w584023 hy x
  have ha : 0 < ‖y x i - y x j‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ((hy.2.1 x).1.ne hij))) 2
  have w286148 : ‖y x i‖ ^ 2 + ‖y x j‖ ^ 2 ≤ w142498 (y x) := by
    rw [← Finset.sum_pair (f := fun k => ‖y x k‖ ^ 2) hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => by positivity
  have w631905 : ‖y x i - y x j‖ ≤ ‖y x i‖ + ‖y x j‖ := norm_sub_le _ _
  have hle : ‖y x i - y x j‖ ^ 2 ≤ 2 * w142498 (y x) := by
    nlinarith [norm_nonneg (y x i - y x j), sq_nonneg (‖y x i‖ - ‖y x j‖)]
  have w463900 := Real.log_le_log ha hle
  rw [Real.log_mul two_ne_zero hN.ne'] at w463900
  simp only [v034202]
  linarith

private theorem w128100 (w245098 : w110100) {U : w166840 X n} (hU : U.w169128) {y : X → v506607 (d + 2)}
    (hy : U.w919787 y) : U.v414791 (v384309 y) := by
  refine ⟨∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i, v034202 y, ∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i,
    fun x => Real.log (‖y x i - y x j‖ ^ 2),
    w000170 w245098 U hU _ _ fun i _ => w000170 w245098 U hU _ _ fun j _ => w455822 hy,
    w000170 w245098 U hU _ _ fun i _ => w000170 w245098 U hU _ _ fun j hj =>
      w676174 w245098 hU hy (Finset.ne_of_mem_erase hj).symm, ?_⟩
  funext x
  simp only [v384309, Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib]

private theorem w821029 {U : w166840 X n} {y : X → v506607 (d + 2)} (hy : U.w919787 y) : U.Le 0 (v384309 y) := by
  refine ⟨∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i, Real.log 2, fun x _ => ?_⟩
  simp only [Pi.zero_apply, v384309, ← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj =>
    w533090 hy x (Finset.ne_of_mem_erase hj).symm

end w421863

theorem w023444 : w584042 := by
  intro l n d X _ U y hU hy
  have w245098 := l.w998366
  refine ⟨w455822 hy, w128100 w245098 hU hy, w821029 hy,
    fun V J w295866 => ⟨hy.1, hy.2.1, fun i => w295866.2.2.2.1 _ (hy.2.2 i)⟩,
    fun E => ⟨continuous_fst.comp continuous_subtype_val, w819709 U hy E⟩, ?_⟩
  intro X' _ π e hπ w684597
  refine ⟨⟨hy.1.comp w684597, fun x => hy.2.1 (π x), fun i => (l.cover n X X' U π e hU hπ).2.2.2.1 _ (hy.2.2 i)⟩, ?_⟩
  rintro E ⟨E₀, ι, w839050, w305883, hinj⟩
  refine ⟨w882919 E₀ E, fun z => ⟨(ι z.1.1, z.1.2), (w305883 z.1.1).trans z.2⟩, ?_, fun z => w305883 z.1.1, ?_⟩
  · exact (((w839050.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  · intro z w h
    have w646440 : π z.1.1 = π w.1.1 := congrArg Prod.fst h
    have hzw := congrArg Prod.snd h
    have hι : ι z.1.1 = ι w.1.1 := congrArg (fun p : (w882919 E₀ E).E => p.1.1) hzw
    have hE : z.1.2 = w.1.2 := congrArg (fun p : (w882919 E₀ E).E => p.1.2) hzw
    exact Subtype.ext (Prod.ext (hinj (Prod.ext w646440 hι)) hE)

end w439130.w705092.v262492

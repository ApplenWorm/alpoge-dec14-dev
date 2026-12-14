import P.M24869

set_option autoImplicit false
noncomputable section
namespace w228282.v542856
open w810138 Matrix MvPolynomial w056784 w056784.v542856
open w299695 (w524132 E w731930 Le w579519 w689939 w848451 w633640 w718892 w938564)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w111303 (G : w486896) (l : w326116) (k : w582045) (b : w920562) (w959335 : w588623) (go : w638137) (sp : w701412) (z : w133879) : w217556 := by
  intro g r M hM hd Γ h1 hN V w246706
  classical
  have H : v405338 := ⟨G.f.w586532, G.f.w524808, l.w057649, l.w051665, l.w176739, l.w751528⟩
  have lv := w668241 hM hd
  have w568345 : v080436 6 g M := lv.mono (by norm_num) le_rfl
  have w113447 := (go g M w568345).good
  have w841755 := b.w860498 g r M _ _ w113447
  obtain ⟨⟨w942810, md'⟩, -⟩ := b.w409611 g r M _ _ w113447
  obtain ⟨D, e, d1, d2⟩ := w775107 l.w556812 w841755 md'
  obtain ⟨w382967, w685942⟩ := w454670 G.f l.w057649 l.w051665 l.w176739 l.w751528 l.w556812 l.w207139 l.w735422 k.w705197 b.hB1 b.w860498 b.w409611 b.w946606 w959335 w113447 hM
    dvd_rfl D (sp g M w568345 r ⊥ D) h1 hN
  obtain ⟨⟨𝒮, s1, s2⟩, w685942⟩ := w685942 V w246706
  obtain ⟨e1, e2⟩ := w672403 w382967 D.w060384
  have n : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨⟨{P | (∃ k, P.IsHomogeneous k) ∧ (fun T => eval (w056784.w596062 M T) P) ∈ 𝒮}, fun P h => h.1, s2.trans (Set.ext fun T =>
    and_congr_right fun _ => ⟨fun h P x => h _ x.2, fun h f x => ?_⟩)⟩, ?_⟩
  · obtain ⟨j, P, p1, -, rfl⟩ := s1 x
    simpa only [w310122] using h P ⟨⟨j, p1⟩, by simpa only [w310122] using x⟩
  rintro δ Dg w384056 h0 ⟨K, _, 𝒢, w456038, w475049, w951878⟩
  obtain ⟨ω, ⟨n1, w570428, w074350⟩, w247127, w187560, w850106⟩ := w961344 z lv D e d1 d2 h0 w456038 w475049
    (Z := up (w982834 g r) (co M) (v081207 (M : ℚ)⁻¹) V) (Set.ext fun T => and_congr_right fun t => by
      rw [w951878]
      refine ⟨fun ⟨p, hp, w410163⟩ P x => ?_, fun h => ⟨v081207 (M : ℚ) T, ⟨(H.w772522 _ t).1, ?_⟩, ?_⟩⟩
      · obtain ⟨j, -, y⟩ := (w475049 P x).1
        exact w398726 y w410163 (w310122 M p ▸ hp.2 P x)
      · rwa [w310122, w985158 (inv_mul_cancel₀ n)]
      · rw [w985158 (inv_mul_cancel₀ n)]; exact w906773 _)
  rw [e2] at w247127 w187560 w850106
  have sub : {W | w228282.w061664 (w982834 g r) (w575016 Γ) (w699632 Γ) V W} ⊆ (fun W' => v954721 (w166590 Γ)
      {p ∈ w982834 g r | v081207 (M : ℚ)⁻¹ p ∈ W'}) '' _ := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := w685942 W o; ⟨W', x, y.symm⟩
  refine ⟨(w247127.image _).subset sub, le_trans (by
    exact_mod_cast ((Set.ncard_le_ncard sub (w247127.image _)).trans (Set.ncard_image_le w247127)).trans w187560) n1, fun W o => ?_⟩
  obtain ⟨⟨W', x1, -, w862646⟩, w023185⟩ := w685942 W o
  refine ⟨fun c => ?_, ?_⟩
  · obtain ⟨j, P, p1, p2, w042049, w182631⟩ := w977073 (x := fun T => co M T ∘ c) (w247127.subset (Set.sep_subset _ fun W' =>
      F.dim (w982834 g r) (F.w357546 (co M)) W' = w228282.dim (w982834 g r) (w575016 Γ) W))
      ((Set.ncard_le_ncard (Set.sep_subset _ _) w247127).trans w187560) fun W' h => by
        have := (w850106 W' h.1).1
        rw [e1, h.2] at this
        exact this c
    refine ⟨j, P, le_trans (by exact_mod_cast p1) w570428, p2, w042049, fun T t => ?_⟩
    obtain ⟨W', w223984, y2, w501625⟩ := w023185 T t
    rw [w310122]; exact w182631 _ ⟨W', ⟨w223984, w501625⟩, y2⟩
  · obtain ⟨_, w223984, 𝔥, T, y2, w501625, rfl⟩ := (w850106 W' x1).2
    obtain ⟨w643958, w822701, w372155⟩ := w929683 H l.w556812 l.w735422 M y2
    refine ⟨_, w862646 _ ⟨w643958, _, w822701, w372155⟩ ?_, w819085 G l hM Γ y2 w501625 w074350⟩
    rw [w101385 H w841755 (by rintro _ ⟨T, t, rfl⟩; rw [w985158 (inv_mul_cancel₀ n)]; exact t.1), Set.image_image]
    simpa only [w985158 (inv_mul_cancel₀ n), Set.image_id'] using w223984
end w228282.v542856

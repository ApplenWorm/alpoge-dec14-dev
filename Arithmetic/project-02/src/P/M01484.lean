import P.M30599

noncomputable section

namespace w439130.w705092.w494574.w911996
open w541206

private theorem w779546 {R : Type} [CommRing R] {g : ℕ} {C C' : w569116 R g} (h₁ : C.w658876 = C'.w658876)
    (h₂ : ∀ j w, C.c j w = C'.c j w) : C = C' := by
  obtain ⟨S, f⟩ := C
  obtain ⟨S', f'⟩ := C'
  dsimp only at h₁
  subst h₁
  congr
  funext j
  ext m
  simpa [w569116.c] using h₂ j (m + j)

private theorem w577897 {R : Type} [CommRing R] {g n : ℕ} {M M' : v296206 R g n}
    (h₁ : M.tow569116 = M'.tow569116) (h₂ : M.val = M'.val) : M = M' := by
  obtain ⟨C, v⟩ := M
  obtain ⟨C', v'⟩ := M'
  dsimp only at h₁ h₂
  subst h₁ h₂
  rfl

private theorem w680837 (w284780 : w112589) {K ι : Type} [Field K] {g n : ℕ} (M : v296206 K g n)
    (M' : ι → v296206 K g n) (hg : 0 < g) (hs : IsUnit (small g : K)) (hM : M.v225906) (h : M.w220208 M') :
    M.tow569116.w220208 fun a => (M' a).tow569116 := by
  refine ⟨fun a => ?_, fun L _ ρ S b D hD => ?_⟩
  · obtain ⟨b, hb⟩ := h.1 a
    exact ⟨b, hb.1⟩
  · obtain ⟨w975856, -, -⟩ := (w284780 K g n M hg hM).2.2.2.2.2.2 L ρ
    have hsL : IsUnit (small g : L) := by simpa using hs.map ρ
    obtain ⟨p, hp, -⟩ := (w284780 L g n (M.map ρ) hg w975856).2.2.2.2.2.1 hsL S b D hD
    obtain ⟨a, ha⟩ := h.2 L ρ S b _ hp
    exact ⟨a, congrArg v296206.tow569116 ha⟩

theorem w170492 : w109584 := by
  intro w436464 w158682 w284780 O K ι _ _ _ _ _ _ g n M M' D μ Φ hg hs hM w721173 hD hiso
  have hsK : IsUnit (small g : K) := by simpa using hs.map (algebraMap O K)
  obtain ⟨a, Dc, Ψ, w058356, w890153, hΨ, -⟩ := w436464.cells.w075092 O K ι g M.tow569116 (fun a => (M' a).tow569116)
    D.tow569116 μ Φ hg hs hM.1 (w680837 w284780 M M' hg hsK hM w721173) hD.1 hiso.1
  choose p hp using fun i =>
    (((w158682 O g D.tow569116 hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.2 Dc 1 Ψ w058356 hΨ).1.exists
  let D' : v296206 O g n := ⟨Dc, p⟩
  have hD' : D'.v225906 := ⟨w058356, fun i => (hp i).1⟩
  have w704827 : D.v463352 D' 1 Ψ := ⟨hΨ, fun i j => (hp i).2 j⟩
  refine ⟨a, D', Ψ, hD', ?_, w704827⟩
  obtain ⟨w730030, -, w954259⟩ := (w284780 O g n D hg hD).2.2.2.2.2.2 K (algebraMap O K)
  obtain ⟨Φ₁, hΦ₁⟩ := w954259 D' 1 Ψ hD' w704827
  rw [map_one] at hΦ₁
  obtain ⟨w477184, -, -⟩ := (w284780 O g n D' hg hD').2.2.2.2.2.2 K (algebraMap O K)
  have w978712 := ((w284780 K g n M hg hM).2.2.2.1 _ μ Φ w730030 hiso).2.2.2 _ 1 Φ₁ w477184 hΦ₁
  rw [mul_one] at w978712
  obtain ⟨b, -, w515705, w791637, w064575, -⟩ := w721173.1 a
  obtain ⟨N, Φ₂, hN, hsN, hΦ₂, -⟩ := (w284780 K g n (M' a) hg w515705).2.1 μ
  have hMN := ((w284780 K g n M hg hM).2.2.2.1 _ 1 w791637 w515705 w064575).2.2.2 N μ Φ₂ hN hΦ₂
  rw [one_mul] at hMN
  have hc : N.tow569116 = (D'.map (algebraMap O K)).tow569116 := by
    refine w779546 (hsN.1.trans w890153.1.symm) fun j w => ?_
    have := hsN.2 (Sum.inl (j, w))
    simp only [v296206.v493246, Sum.elim_inl, v185394.v668546] at this
    rw [this]
    exact (w890153.2 j w).symm
  have w495075 : M.tow569116.v463352 (D'.map (algebraMap O K)).tow569116 μ (w791637.trans Φ₂) := hc ▸ hMN.1
  have hΘ := (w436464.cells.w793905 K g M.tow569116 μ hM.1).1 _ _ _ hg hsK.ne_zero w495075 w978712.1
  have w573381 : N.val = (D'.map (algebraMap O K)).val := by
    funext i
    have hu := (((w158682 K g M.tow569116 hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 _ μ _ w477184.1 w978712.1).1
    refine hu.unique ⟨hc ▸ hN.2 i, fun j => ?_⟩ ⟨w477184.2 i, w978712.2 i⟩
    rw [← hΘ]
    exact hMN.2 i j
  rw [← w577897 hc w573381]
  exact hsN

end w439130.w705092.w494574.w911996

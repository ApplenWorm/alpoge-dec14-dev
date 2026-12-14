import P.M30599

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w494574.w911996.w609187
open w541206
open HahnSeries (single)

theorem w224480 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g n : ℕ} (M : v296206 R g n)
    (ρ : R →+* R') (ρ' : R' →+* R'') : (M.map ρ).map ρ' = M.map (ρ'.comp ρ) := by
  rfl

theorem w498798 (w436464 : w900437) (w158682 : w953830)
    {R ι : Type} [CommRing R] {g n : ℕ} (M : v296206 R g n) (C' : ι → w569116 R g) (hg : 0 < g)
    (w740289 : IsUnit (small g : R)) (hM : M.v225906) (w721173 : M.tow569116.w220208 C') :
    ∃ p : ι → Fin n → ℕ → R, M.w220208 fun a => ⟨C' a, p a⟩ := by
  have hS := w436464.cells.w930249
  have key : ∀ a, ∃ (b : Fin (2 * g) → R) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), M.tow569116.w869807 (C' a).w658876 b (C' a) ∧
      M.tow569116.v463352 (C' a) 1 Φ ∧ Φ (M.v688623 b) = single (-(2 * g : ℕ) : ℤ) 1 := by
    intro a
    obtain ⟨b, hb⟩ := w721173.1 a
    obtain ⟨Φ, hΦ, w181837⟩ := hb.1.2.2.2
    exact ⟨b, Φ, hb, hΦ, w181837⟩
  choose b Φ w050337 hiso w181837 using key
  have w362322 : ∀ a (i : Fin n), ∃ q : ℕ → R, w884527 (C' a) q ∧ ∀ j, M.val i j = v080867 q (Φ a (M.f j)) := by
    intro a i
    obtain ⟨q, hq, -⟩ := ((w158682 R g M.tow569116 hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 (C' a) 1 (Φ a)
      (w050337 a).1.2.1 (hiso a) |>.1
    exact ⟨q, hq⟩
  choose q hq hqv using w362322
  refine ⟨q, fun a => ⟨b a, w050337 a, ⟨(w050337 a).1.2.1, fun i => hq a i⟩, Φ a, ⟨hiso a, fun i j => hqv a i j⟩, w181837 a⟩,
    fun L _ ρ S b' D hD => ?_⟩
  obtain ⟨a, w838079⟩ := w721173.2 L ρ S b' D.tow569116 hD.1
  refine ⟨a, ?_⟩
  have hva : (C' a).v225906 := (w050337 a).1.2.1
  have hML := (hS.w814691 R g M.tow569116 hM.1).2.2.2.2.2.1 L ρ
  have w686387 := (hS.w814691 R g (C' a) hva).2.2.2.2.2.1 L ρ
  obtain ⟨Φ', w763155, hcomm⟩ := (((hS.w700253 R).2 1).2 (Φ a) (hiso a).1).2.2.1 L ρ
  have w752827 : (M.tow569116.map ρ).v463352 ((C' a).map ρ) (Units.map (ρ : R →* L) 1) Φ' :=
    hML.2.2.2.2 (C' a) 1 (Φ a) Φ' hva (hiso a) w763155 hcomm
  rw [map_one] at w752827
  obtain ⟨Φ₁, hΦ₁, -⟩ := hD.2.2
  have w149333 : (small g : L) ≠ 0 := by
    have := (w740289.map ρ).ne_zero
    simpa using this
  have w076390 : Φ₁ = Φ' := by
    have h1 : (M.tow569116.map ρ).v463352 ((C' a).map ρ) 1 Φ₁ := by
      rw [← w838079]
      exact hΦ₁.1
    exact (w436464.cells.w793905 L g (M.tow569116.map ρ) 1 hML.1).1 _ _ _ hg w149333 h1 w752827
  have w107972 : ∀ i, D.val i = ρ ∘ q a i := by
    intro i
    have hP := (w158682 R g M.tow569116 hM.1).2 (M.val i) (hM.2 i)
    have hPL := (w158682 L g (M.tow569116.map ρ) hML.1).2 (ρ ∘ M.val i) (hP.2.2.2.2.1 L ρ).1
    have huniq := (hPL.2.2.2.2.2 ((C' a).map ρ) 1 Φ' w686387.1 w752827).1
    have hQ := (w158682 R g (C' a) hva).2 (q a i) (hq a i)
    refine huniq.unique ⟨?_, fun j => ?_⟩ ⟨(hQ.2.2.2.2.1 L ρ).1, fun j => ?_⟩
    · rw [← w838079]
      exact hD.2.1.2 i
    · rw [← w076390]
      exact hΦ₁.2 i j
    · change ρ (M.val i j) = _
      rw [hqv a i j, ← (hQ.2.2.2.2.1 L ρ).2, ← hcomm]
      rfl
  cases D with
  | mk C v =>
    change C = (C' a).map ρ at w838079
    subst w838079
    change (⟨(C' a).map ρ, v⟩ : v296206 L g n) = ⟨(C' a).map ρ, fun i => ρ ∘ q a i⟩
    congr 1
    funext i
    exact w107972 i

theorem w700411 (w284780 : w112589) {K K' ι : Type} [Field K] [Field K'] (ρ : K →+* K')
    {g n : ℕ} (hg : 0 < g) {M : v296206 K g n} {M' : ι → v296206 K g n} (hM : M.v225906)
    (h : M.w220208 M') : (M.map ρ).w220208 (fun a => (M' a).map ρ) := by
  refine ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩
  · obtain ⟨b, hb⟩ := h.1 a
    exact ⟨ρ ∘ b, ((w284780 K g n M hg hM).2.2.2.2.2.2 K' ρ).2.1 _ _ _ hb⟩
  · rw [w224480] at hD
    obtain ⟨a, ha⟩ := h.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, by rw [ha, w224480]⟩

end w439130.w705092.w494574.w911996.w609187

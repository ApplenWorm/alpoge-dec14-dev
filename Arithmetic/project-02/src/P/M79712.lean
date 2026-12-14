import P.M45309
import P.M95348

noncomputable section

namespace w439130.w705092.w494574.w209264

open w541206.w676963
open w541206.w676963 Set Cone w541206
open scoped LaurentSeries

namespace w530764

variable {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ}

theorem v867253 (ρ : R →+* R') (y : R⸨X⸩) (k : ℤ) : (y.map ρ).coeff k = ρ (y.coeff k) := rfl

theorem w563142 (C : w569116 R g) (ρ : R →+* R') {a : ℕ} (b : Fin a → R) :
    (C.map ρ).v688623 (ρ ∘ b) = (C.v688623 b).map ρ := by
  ext k
  simp [w569116.v688623, w569116.map, map_sum]

theorem w293322 (ρ : R →+* R') (m : ℤ) :
    (HahnSeries.single m (1 : R)).map ρ = HahnSeries.single m (1 : R') := by
  ext k
  rw [v867253, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

theorem w121456 (pl : w953830) (cells : w541206.v476208.v174840) {M : v296206 R g n} (hM : M.v225906)
    (ρ : R →+* R') : (M.map ρ).v225906 :=
  ⟨((cells.w930249.w814691 R g M.tow569116 hM.1).2.2.2.2.2.1 R' ρ).1,
    fun i => (((pl R g M.tow569116 hM.1).2 _ (hM.2 i)).2.2.2.2.1 R' ρ).1⟩

theorem w976866 (pl : w953830) (cells : w541206.v476208.v174840) {M D : v296206 R g n}
    (hM : M.v225906) {S : Finset ℕ} {b : Fin (2 * g) → R} (h : M.w869807 S b D) (ρ : R →+* R') :
    (M.map ρ).w869807 S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨⟨⟨hb, -, hS, -⟩, hN, w513829⟩, hD, Φ, ⟨hI, w573381⟩, hΦ⟩ := h
  obtain ⟨Φ', w763155, w700779⟩ := ((cells.w930249.w700253 R).2 1).2 Φ hI.1 |>.2.2.1 R' ρ
  have w668883 := (cells.w930249.w814691 R g M.tow569116 hM.1).2.2.2.2.2.1 R' ρ |>.2.2.2.2
    D.tow569116 1 Φ Φ' hD.1 hI w763155 w700779
  have w866059 := (cells.w930249.w814691 R g D.tow569116 hD.1).2.2.2.2.2.1 R' ρ
  rw [map_one] at w668883
  have w044520 : Φ' ((M.map ρ).v688623 (ρ ∘ b)) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 := by
    show Φ' ((M.tow569116.map ρ).v688623 (ρ ∘ b)) = _
    rw [w563142, w700779, hΦ, w293322]
  refine ⟨⟨⟨fun h hh => ?_, w866059.1, hS, Φ', w668883, w044520⟩, w866059.2.2.1 hN, ?_⟩,
    w121456 pl cells hD ρ, Φ', ⟨w668883, fun i j => ?_⟩, w044520⟩
  · show ρ (b h) = 0
    rw [hb h hh, map_zero]
  · show IsUnit (D.tow569116.map ρ).v511422
    rw [w866059.2.1]
    exact w513829.map ρ
  · show ρ (M.val i j) = v080867 (ρ ∘ D.val i) (Φ' ((M.f j).map ρ))
    rw [w700779, w573381 i j]
    exact ((((pl R g D.tow569116 hD.1).2 _ (hD.2 i)).2.2.2.2.1 R' ρ).2 (Φ (M.f j))).symm

end w530764

theorem w530764 : w579654 := by
  intro w686596 g n R R' ι _ _ ρ M _ _ hM
  refine ⟨w530764.w121456 w686596.w158682 w686596.cells hM ρ,
    fun S b D h => w530764.w976866 w686596.w158682 w686596.cells hM h ρ,
    fun M' w721173 => ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩⟩
  · obtain ⟨b, hb⟩ := w721173.1 a
    exact ⟨ρ ∘ b, w530764.w976866 w686596.w158682 w686596.cells hM hb ρ⟩
  · obtain ⟨a, rfl⟩ := w721173.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, rfl⟩

end w439130.w705092.w494574.w209264

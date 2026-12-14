module
public import P.M19866

@[expose] public section

noncomputable section

namespace w439130.w611278.w141474

open w439130.v587466 TensorProduct v160468

private theorem w347125 {B K ι : Type} [CommRing B] [Field K] [Algebra B K]
    {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a c : ι) :
    ((((w475831 B hy o a * (w475831 B hy o c)⁻¹ : (w208618 B y)ˣ) : w208618 B y)) : K) =
      y a / y c := by
  simp [w475831, div_mul_div_cancel₀ (hy o)]

theorem w052555 : w828302 := by
  intro hc hf hb hd R K _ _ _ g F B T _ _ _ _ _ π w926297
  obtain ⟨hinj, -, w721131, w307406, -⟩ := w926297
  have hy := F.w867504
  have : Nonempty F.w069212 := ⟨F.origin⟩
  obtain ⟨w003287, hadj, w387345⟩ := hc B K F.w069212 F.coord hy F.origin
  obtain ⟨e, he, w477261⟩ := hb B K F.w069212 F.w400530 g F.coord π.w382116 π.base hy
    π.w401934 (hf B K F.w069212 F.w400530 g F.coord π.w382116 F.origin hy
      (π.faithful F.origin))
  have w430188 : ∀ c a b, e.repr (KaehlerDifferential.D B (w208618 B F.coord)
      ((w475831 B hy F.origin a * (w475831 B hy F.origin c)⁻¹ : (w208618 B F.coord)ˣ) :
        w208618 B F.coord)) b ∈ w709580 B (w475831 B hy F.origin) c := by
    intro c a b
    rw [w003287]
    obtain ⟨u, hu⟩ : IsUnit (w678951 (π.w382116.minor π.base) b) := by
      unfold w678951
      split_ifs
      exacts [isUnit_one, π.w401934]
    have hmem : (((w475831 B hy F.origin a * (w475831 B hy F.origin c)⁻¹ :
        (w208618 B F.coord)ˣ) : w208618 B F.coord) : K) ∈ w667821 B F.coord c := by
      rw [w347125]
      exact w834210 F.coord a c
    have w573381 := π.w382116.w597762 hy π.base b hmem
    rw [← he, ← hu] at w573381
    have h := Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (↑u⁻¹ : B)) w573381
    rwa [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at h
  have hsum : ∀ c a, ∃ (m : ℕ) (u v : Fin m → w208618 B F.coord),
      (∀ i, u i ∈ w709580 B (w475831 B hy F.origin) c ∧
        v i ∈ w709580 B (w475831 B hy F.origin) c) ∧
      e a = ∑ i, u i • KaehlerDifferential.D B (w208618 B F.coord) (v i) := by
    intro c a
    obtain ⟨m, u, v, huv, h⟩ := w477261 c a
    exact ⟨m, u, v, fun i => ⟨(w003287 c _).2 (huv i).1, (w003287 c _).2 (huv i).2⟩, h⟩
  let : Algebra (w208618 B F.coord) (T ⊗[B] w208618 B F.coord) :=
    Algebra.TensorProduct.rightAlgebra
  obtain ⟨𝒟, h1, h2, h3, h4, h5, w911673, -, w376869⟩ := hd B (w208618 B F.coord) T
    (T ⊗[B] w208618 B F.coord) F.w069212 g F.order (F.order + 2)
    (w688765 B T F.coord) (w475831 B hy F.origin) (w191057 F B T) F.origin e
    (by omega) (Units.ext (Subtype.ext (div_self (hy _)))) (fun _ => rfl) hadj
    (fun c => w387345 c (π.smooth c)) w430188 hsum hinj w721131 (w307406 2 F.order le_rfl)
  refine ⟨𝒟, h1, fun v => ?_, h3, h4, h5, w911673, fun i v => ?_⟩
  · rw [h2]
    rfl
  · rw [w376869]
    exact he v i

end w439130.w611278.w141474

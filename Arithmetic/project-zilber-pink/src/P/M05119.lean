import Mathlib
import P.M33870
import P.M62015
import P.M61691
import P.M53053
import P.M11268
import P.M84776
import P.M89709
import P.M01047
import P.M45155
import P.M85065

namespace v648205

open NumberField IsDedekindDomain w636409

noncomputable section

private theorem w599698 (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (x : ℝ) :
    {v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.Finite := by
  apply (v481545.w919143 (K := F) ⌊x⌋₊).subset
  intro v w573381
  exact Nat.le_floor w573381.2

private theorem w889082 (F : Type) [Field F] [NumberField F] :
    {w : HeightOneSpectrum (𝓞 F) | w.asIdeal ∣ differentIdeal ℤ (𝓞 F)}.Finite :=
  Ideal.finite_factors (differentIdeal_ne_bot)

private theorem w215346 {C T n z U A c w971503 w643057 w670450 : ℝ} (hC : 0 ≤ C) (hn : 0 < n) (hz : 0 < z)
    (hc : c * z = U * n) (habs : |A - w670450 / n| ≤ C * T / n) (w767853 : U ≤ A)
    (hAU : A ≤ U + w971503 + w643057) (hB1 : n * w971503 ≤ 2 * T) (w347809 : n * w643057 ≤ 2 * T) :
    |c - 1 / z * w670450| ≤ (C + 4) * (1 / z) * T := by
  have hc' : c = U * n / z := by rw [eq_div_iff hz.ne']; linarith
  have hsplit : c - 1 / z * w670450 = (n / z) * (U - w670450 / n) := by rw [hc']; field_simp
  have hdiff : |U - A| ≤ w971503 + w643057 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have w036682 : |U - w670450 / n| ≤ C * T / n + (w971503 + w643057) := by
    calc |U - w670450 / n| ≤ |U - A| + |A - w670450 / n| := abs_sub_le _ _ _
      _ ≤ (w971503 + w643057) + C * T / n := add_le_add hdiff habs
      _ = C * T / n + (w971503 + w643057) := by ring
  rw [hsplit, abs_mul, abs_of_nonneg (by positivity)]
  calc n / z * |U - w670450 / n| ≤ (n / z) * (C * T / n + (w971503 + w643057)) := by gcongr
    _ = (C * T + (n * w971503 + n * w643057)) / z := by field_simp
    _ ≤ (C * T + (2 * T + 2 * T)) / z := by gcongr
    _ = (C + 4) * (1 / z) * T := by field_simp; ring

private theorem w515329 {n w971503 w652317 w986635 N T : ℝ} (hB1 : w971503 ≤ w652317 * w986635) (hN : N = w652317 * n)
    (hn : 0 ≤ n) (hsx : 0 ≤ w986635) (w815254 : 0 ≤ N) (w944431 : w986635 * N * 0.69 ≤ T) :
    n * w971503 ≤ 2 * T := by
  have h1 : n * w971503 ≤ w986635 * N := by rw [hN]; nlinarith
  have h2 : 0 ≤ w986635 * N := mul_nonneg hsx w815254
  nlinarith

private theorem w232627 {n w643057 lE ℓ w986635 T w553964 : ℝ} (w347809 : w643057 * w553964 ≤ lE) (hdisc : n * lE ≤ ℓ)
    (hn : 0 ≤ n) (w019408 : 0 ≤ w643057) (hlg : 0.69 < w553964) (w857782 : w986635 * ℓ ≤ T) (hsx : 1 ≤ w986635)
    (hℓ : 0 ≤ ℓ) : n * w643057 ≤ 2 * T := by
  have h1 : n * w643057 * w553964 ≤ ℓ := by nlinarith
  have h2 : n * w643057 * 0.69 ≤ ℓ := by nlinarith [mul_nonneg hn w019408]
  nlinarith

theorem w347210 {C : ℝ} (hC : 0 ≤ C) (h : w363873 C) :
    w713539 (C + 4) := by
  intro K L _ _ _ _ _ _ σ x hx
  have hab := h (w871426 σ) L (w595039 σ) (w080822 σ) x hx
  set E := w871426 σ with hE
  set n : ℕ := orderOf σ with hn
  set z : ℕ := Nat.card (Subgroup.centralizer ({σ} : Set Gal(L/K))) with hz
  set U : ℕ := (w613418 σ x).ncard with hU
  set w649985 : Set (HeightOneSpectrum (𝓞 E)) :=
    {w ∈ w698405 (w080822 σ) | (Ideal.absNorm w.asIdeal : ℝ) ≤ x} with hS2
  set w380604 : Set (HeightOneSpectrum (𝓞 E)) :=
    {w | (Ideal.absNorm w.asIdeal : ℝ) ≤ x ∧ ¬ (Ideal.absNorm w.asIdeal).Prime} with w139564
  set w403649 : Set (HeightOneSpectrum (𝓞 E)) :=
    {w | w.asIdeal ∣ differentIdeal ℤ (𝓞 E)} with w343076
  have hA : w092037 (w698405 (w080822 σ)) x = w649985.ncard := rfl
  have w371901 : U * n = z * w092037 (w698405 σ) x := w115785 σ x
  have hnpos : 0 < n := orderOf_pos σ
  have hzpos : 0 < z := Nat.card_pos
  have w640374 : w649985.Finite := w599698 _ _ x
  have w767853 : U ≤ w649985.ncard := by
    rw [hU, ← (w159640 σ x).ncard_image]
    apply Set.ncard_le_ncard _ w640374
    rintro _ ⟨Q, hQ, rfl⟩
    exact w989023 σ x hQ
  have hAU : w649985.ncard ≤ U + w380604.ncard + w403649.ncard := by
    have hsub : w649985 ⊆ (w271174 E '' w613418 σ x ∪ w380604) ∪ w403649 := by
      rintro w ⟨hw, hwx⟩
      by_cases hp : (Ideal.absNorm w.asIdeal).Prime
      · by_cases hd : w.asIdeal ∣ differentIdeal ℤ (𝓞 E)
        · exact Or.inr hd
        · obtain ⟨Q, hQ, w662433⟩ := w204453 w hw hp hd
          exact Or.inl (Or.inl ⟨Q, ⟨hQ.1, hQ.2.1, hQ.2.2.trans hwx⟩, w662433⟩)
      · exact Or.inl (Or.inr ⟨hwx, hp⟩)
    have hfin : ((w271174 E '' w613418 σ x ∪ w380604) ∪ w403649).Finite :=
      (((w595089 σ x).image _).union
        ((w599698 E Set.univ x).subset (fun w hw => ⟨trivial, hw.1⟩))).union
        (w889082 E)
    calc w649985.ncard ≤ ((w271174 E '' w613418 σ x ∪ w380604) ∪ w403649).ncard :=
          Set.ncard_le_ncard hsub hfin
      _ ≤ (w271174 E '' w613418 σ x ∪ w380604).ncard + w403649.ncard := Set.ncard_union_le _ _
      _ ≤ (w271174 E '' w613418 σ x).ncard + w380604.ncard + w403649.ncard := by
          gcongr; exact Set.ncard_union_le _ _
      _ ≤ U + w380604.ncard + w403649.ncard := by
          gcongr; exact Set.ncard_image_le (w595089 σ x)
  have hB1 : (w380604.ncard : ℝ) ≤ Module.finrank ℚ E * √x :=
    w186419 E x (by linarith)
  have w347809 : (w403649.ncard : ℝ) * Real.log 2 ≤ w025156 E := w506087 E
  have w912463 : w732168 σ = 1 / (z : ℝ) := w442023 σ
  have w182238 : w732168 (w080822 σ) = 1 / (n : ℝ) := by
    rw [w490266 (w595039 σ), w346927]
  have w188591 : (Module.finrank ℚ L : ℝ) = Module.finrank ℚ E * n := by
    rw [w096450 σ]; push_cast; ring
  have hdisc : (n : ℝ) * w025156 E ≤ w025156 L := by
    have := w852144 E L
    rwa [w108006] at this
  have hℓ : 0 ≤ w025156 L := w425606 L
  have w203211 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have w922451 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hsx : 1 ≤ √x := Real.one_le_sqrt.mpr (by linarith)
  have w815254 : 0 ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_nonneg _
  set T := √x * (w025156 L + Module.finrank ℚ L * Real.log x) with hT
  have w857782 : √x * w025156 L ≤ T := by
    rw [hT]; nlinarith [Real.sqrt_nonneg x, mul_nonneg w815254 (le_trans (Real.log_nonneg (by norm_num)) w922451)]
  have w944431 : √x * Module.finrank ℚ L * 0.69 ≤ T := by
    rw [hT]; nlinarith [Real.sqrt_nonneg x, mul_nonneg (Real.sqrt_nonneg x) w815254]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have w484762 : (0 : ℝ) < z := by exact_mod_cast hzpos
  have habs : |(w649985.ncard : ℝ) - w670450 x / n| ≤ C * T / n := by
    have e1 : w732168 (w080822 σ) * w670450 x = w670450 x / n := by rw [w182238]; ring
    have e2 : C * w732168 (w080822 σ) * √x *
        (w025156 L + Module.finrank ℚ L * Real.log x) = C * T / n := by rw [w182238, hT]; ring
    rw [← hA, ← e1, ← e2]; exact hab
  have w758682 : (U : ℝ) ≤ w649985.ncard := by exact_mod_cast w767853
  have w974072 : (w649985.ncard : ℝ) ≤ U + w380604.ncard + w403649.ncard := by exact_mod_cast hAU
  have hcz : (w092037 (w698405 σ) x : ℝ) * z = U * n := by
    have : (U : ℝ) * n = z * w092037 (w698405 σ) x := by exact_mod_cast w371901
    linarith
  have w167339 : (n : ℝ) * w380604.ncard ≤ 2 * T := w515329 hB1 w188591 hnR.le (Real.sqrt_nonneg x) w815254 w944431
  have w915371 : (n : ℝ) * w403649.ncard ≤ 2 * T :=
    w232627 w347809 hdisc hnR.le (Nat.cast_nonneg _) w203211 w857782 hsx hℓ
  rw [w912463]
  have hgoal : (C + 4) * (1 / (z : ℝ)) * √x * (w025156 L + Module.finrank ℚ L * Real.log x) =
      (C + 4) * (1 / (z : ℝ)) * T := by rw [hT]; ring
  rw [hgoal]
  exact w215346 hC hnR w484762 hcz habs w758682 w974072 w167339 w915371

theorem w886207 {C : ℝ} (hC : 0 ≤ C) (h : w413646 C) :
    w737587 C := by
  intro K L _ _ _ _ _ _ σ hn
  obtain ⟨w, hw, hp, hd, hle⟩ := h (w871426 σ) L (w595039 σ) (w080822 σ) hn
  have hd' := w368382 (L := L) w hd
  obtain ⟨Q, hQ, w662433⟩ := w204453 w hw hp hd'
  have hnorm := w630962 hQ
  rw [w662433] at hnorm
  refine ⟨w271174 K Q, ⟨Q.asIdeal, Q.isMaximal, rfl, hQ.1, hQ.2.1⟩, ?_, ?_⟩
  · show (Ideal.absNorm (Q.asIdeal.under (𝓞 K))).Prime
    rw [← hnorm]; exact hp
  · show (Ideal.absNorm (Q.asIdeal.under (𝓞 K)) : ℝ) ≤ C * w025156 L ^ 2
    rw [← hnorm]; exact hle

end

end v648205

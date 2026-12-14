import Mathlib
import P.M33870
import P.M62015
import P.M61691
import P.M53053
import P.M05119
import P.M11268
import P.M45155
import P.M84776
import P.M89709
import P.M01047
import P.M44572
import P.M65353

namespace v648205
namespace w122608

open NumberField IsDedekindDomain

private theorem w437500 (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (x : ℝ) :
    {v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.Finite := by
  apply (v481545.w919143 (K := F) ⌊x⌋₊).subset
  intro v w573381
  exact Nat.le_floor w573381.2

private theorem w286621 (F : Type) [Field F] [NumberField F] :
    {w : HeightOneSpectrum (𝓞 F) | w.asIdeal ∣ differentIdeal ℤ (𝓞 F)}.Finite :=
  Ideal.finite_factors (differentIdeal_ne_bot)

private theorem w258573 {C T n z U A c w971503 w643057 w670450 : ℝ} (hn : 0 < n) (hz : 0 < z)
    (hc : c * z = U * n) (habs : |A - w670450 / n| ≤ C * T / n) (w767853 : U ≤ A)
    (hAU : A ≤ U + w971503 + w643057) (hB : n * w971503 + n * w643057 ≤ T / 2) :
    |c - 1 / z * w670450| ≤ (C + 1 / 2) * (1 / z) * T := by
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
    _ ≤ (C * T + T / 2) / z := by gcongr
    _ = (C + 1 / 2) * (1 / z) * T := by field_simp

private theorem w056147 {n w971503 w643057 w652317 lE w986635 N T w553964 ℓ lx : ℝ} (hB1 : w971503 ≤ w652317 * w986635)
    (hN : N = w652317 * n) (hn : 0 ≤ n) (hsx : 31 ≤ w986635) (w815254 : 0 ≤ N)
    (w347809 : w643057 * w553964 ≤ lE) (hdisc : n * lE ≤ ℓ) (w019408 : 0 ≤ w643057) (hlg : 0.69 < w553964)
    (hℓ : 0 ≤ ℓ) (w246520 : 6.2 ≤ lx) (hT : T = w986635 * (ℓ + N * lx)) :
    n * w971503 + n * w643057 ≤ T / 2 := by
  have h1 : n * w971503 ≤ w986635 * N := by rw [hN]; nlinarith
  have h2 : n * w643057 * 0.69 ≤ ℓ := by nlinarith [mul_nonneg hn w019408]
  have h3 : 0 ≤ w986635 * N := mul_nonneg (by linarith) w815254
  have h4 : w986635 * N * 6.2 ≤ w986635 * N * lx := by nlinarith
  have h5 : 31 * ℓ ≤ w986635 * ℓ := by nlinarith
  rw [hT]
  nlinarith

open w636409 in
private theorem w875277 {C : ℝ} (h : w363873 C) (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (σ : Gal(L/K)) (x : ℝ)
    (hx0 : 1000 ≤ x) :
    |(w092037 (w698405 σ) x : ℝ) - w732168 σ * w670450 x| ≤
      (C + 1 / 2) * w732168 σ * √x * (w025156 L + Module.finrank ℚ L * Real.log x) := by
  have hx : 2 ≤ x := by linarith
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
  have w640374 : w649985.Finite := w437500 _ _ x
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
        ((w437500 E Set.univ x).subset (fun w hw => ⟨trivial, hw.1⟩))).union
        (w286621 E)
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
  have w246520 : 6.2 ≤ Real.log x := by
    have e : Real.log ((2 : ℝ) ^ 9) = 9 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have : Real.log ((2 : ℝ) ^ 9) ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hsx : 31 ≤ √x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have w815254 : 0 ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_nonneg _
  set T := √x * (w025156 L + Module.finrank ℚ L * Real.log x) with hT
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
  have hB : (n : ℝ) * w380604.ncard + n * w403649.ncard ≤ T / 2 :=
    w056147 hB1 w188591 hnR.le hsx w815254 w347809 hdisc (Nat.cast_nonneg _) w203211 hℓ w246520 hT
  rw [w912463]
  have hgoal : (C + 1 / 2) * (1 / (z : ℝ)) * √x * (w025156 L + Module.finrank ℚ L * Real.log x) =
      (C + 1 / 2) * (1 / (z : ℝ)) * T := by rw [hT]; ring
  rw [hgoal]
  exact w258573 hnR w484762 hcz habs w758682 w974072 hB

open w636409 in
private theorem w611725 {C : ℝ} (hC : 3 / 2 ≤ C) (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (σ : Gal(L/K)) (x : ℝ)
    (hx : 2 ≤ x) (hx' : x ≤ 1000) :
    |(w092037 (w698405 σ) x : ℝ) - w732168 σ * w670450 x| ≤
      (C + 1 / 2) * w732168 σ * √x * (w025156 L + Module.finrank ℚ L * Real.log x) := by
  have hcd : 0 ≤ w732168 σ := by unfold w732168; positivity
  have hN1 : (1 : ℝ) ≤ Module.finrank ℚ L :=
    Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := L))
  have w463900 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsq : 0 ≤ √x := Real.sqrt_nonneg x
  have hℓ : 0 ≤ w025156 L := w425606 L
  have hP := w028259 x hx (by linarith)
  have w810971 := w364520 σ x (by linarith)
  have w467514 := w314526 x hx (by linarith)
  have w596210 : 0 ≤ w670450 x := by
    unfold w670450
    apply intervalIntegral.integral_nonneg hx
    intro u hu
    have : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
    positivity
  have hc0 : (0 : ℝ) ≤ w092037 (w698405 σ) x := Nat.cast_nonneg _
  have hM : 0 ≤ 3 / 2 * √x * Real.log x := by positivity
  have w434184 : 0 ≤ w732168 σ * Module.finrank ℚ L := mul_nonneg hcd (by linarith)
  have hA : (w092037 (w698405 σ) x : ℝ) ≤
      w732168 σ * Module.finrank ℚ L * (3 / 2 * √x * Real.log x) :=
    w810971.trans (mul_le_mul_of_nonneg_left hP w434184)
  have hB : w732168 σ * w670450 x ≤
      w732168 σ * Module.finrank ℚ L * (3 / 2 * √x * Real.log x) := by
    have h1 : w732168 σ * w670450 x ≤ w732168 σ * (3 / 2 * √x * Real.log x) :=
      mul_le_mul_of_nonneg_left w467514 hcd
    nlinarith [mul_nonneg (mul_nonneg hcd hM) (sub_nonneg.mpr hN1)]
  have hR : w732168 σ * Module.finrank ℚ L * (3 / 2 * √x * Real.log x) ≤
      (C + 1 / 2) * w732168 σ * √x * (w025156 L + Module.finrank ℚ L * Real.log x) := by
    have e : (C + 1 / 2) * w732168 σ * √x * (w025156 L + Module.finrank ℚ L * Real.log x) -
        w732168 σ * Module.finrank ℚ L * (3 / 2 * √x * Real.log x) =
        (C + 1 / 2) * (w732168 σ * √x * w025156 L) +
          (C - 1) * (w732168 σ * √x * Module.finrank ℚ L * Real.log x) := by ring
    have h1 : 0 ≤ w732168 σ * √x * w025156 L := by positivity
    have h2 : 0 ≤ w732168 σ * √x * Module.finrank ℚ L * Real.log x := by positivity
    have h3 : 0 ≤ (C + 1 / 2) * (w732168 σ * √x * w025156 L) :=
      mul_nonneg (by linarith) h1
    have h4 : 0 ≤ (C - 1) * (w732168 σ * √x * Module.finrank ℚ L * Real.log x) :=
      mul_nonneg (by linarith) h2
    linarith
  have w378259 : 0 ≤ w732168 σ * w670450 x := mul_nonneg hcd w596210
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem w219226 {C : ℝ} (hC : 3 / 2 ≤ C) (h : w363873 C) :
    w713539 (C + 1 / 2) := by
  intro K L _ _ _ _ _ _ σ x hx
  rcases le_or_gt 1000 x with h1 | h1
  · exact w875277 h K L σ x h1
  · exact w611725 hC K L σ x hx h1.le

end w122608
end v648205


module
public import P.M27813
public import P.M35832
public import P.M62097
public import P.M80024

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace w433795

variable {s : w119141} {d : ℕ} {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
  {e : Fin (w738265 s.σ.g d) → X.K} (C : w433795 la X e) {J : ℝ}
  (he : X.v162710 J e) {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)
include he

theorem w421145 : C.w581733 (C.pair l).1 (C.pair l).2 hl := by
  classical
  obtain ⟨e', w929335, w664634, w681963, hA, hB, w365556⟩ := C.w253013 l hl
  have w365380 := C.w442916 he hl (C.pair l).1 w681963 hA
  have w769371 := C.w442916 he hl (C.pair l).2 w681963 hB
  set A := (C.pair l).1
  set B := (C.pair l).2
  set R := (X.place l hl).reduction
  set n := s.σ.w095456
  set w833574 := w093574 X.F X.x (X.place l hl).coord
  have w284325 : ∀ a, algebraMap X.K X.L (e a / w833574 ^ 4) ∈ R.W := fun a => by
    have hmem : e a ∈ w023397 l e := ⟨Pi.single a 1, fun b => by
      by_cases hb : b = a
      · subst hb; simp
      · simp [hb], by simp [Pi.single_apply]⟩
    rw [he.w867077 l hl] at hmem
    exact hmem.mem
  have hσ : ∀ c j, algebraMap X.K X.L (w816767 e (la c) j / w833574 ^ 4) ∈ R.W ∧
      R.v711957 (algebraMap X.K X.L (w816767 e (la c) j / w833574 ^ 4)) = w816767 e' (la c) j := fun c j => by
    have e1 : algebraMap X.K X.L (w816767 e (la c) j / w833574 ^ 4) =
        w807636 (fun a => algebraMap X.K X.L (e a / w833574 ^ 4)) (la c j) := by
      simp only [w816767, w807636, Finset.sum_div, map_sum, mul_div_assoc, map_mul, map_natCast]
    obtain ⟨h1, h2⟩ := v760493.w929763 w284325 (la c j)
    refine ⟨e1 ▸ h1, ?_⟩
    rw [e1, h2]
    exact congrArg (fun f => w807636 f (la c j)) (funext fun a => (w681963 a).symm)
  have w671926 : w816767 e' (la A) 0 ≠ 0 := hA.v915263.1
  have w961853 : R.v055553 (algebraMap X.K X.L (w816767 e (la A) 0 / w833574 ^ 4)) = 1 :=
    v760493.w275686.1 (by rw [(hσ A 0).2]; exact w671926)
  have w714891 : w833574 ≠ 0 := fun h => by
    rw [h, zero_pow (by norm_num), div_zero, map_zero, map_zero] at w961853
    exact zero_ne_one w961853
  have w502249 : ∀ j, algebraMap X.K X.L (C.w975593 A B j) =
      algebraMap X.K X.L (w816767 e (la B) j / w833574 ^ 4) / algebraMap X.K X.L (w816767 e (la A) 0 / w833574 ^ 4) :=
    fun j => by rw [← map_div₀, div_div_div_cancel_right₀ (pow_ne_zero 4 w714891)]; rfl
  have w775088 : ∀ j, algebraMap X.K X.L (C.w975593 A B j) ∈ R.W ∧
      R.v711957 (algebraMap X.K X.L (C.w975593 A B j)) = w816767 e' (la B) j / w816767 e' (la A) 0 :=
    fun j => by
      rw [w502249, ← (hσ B j).2, ← (hσ A 0).2]
      exact v760493.w690201 (hσ B j).1 w961853
  have w012822 : R.v055553 (algebraMap X.K X.L (C.w975593 A B 0)) = 1 :=
    v760493.w275686.1 (by rw [(w775088 0).2]; exact div_ne_zero hB.v915263.1 w671926)
  have w624778 : R.v055553 (algebraMap X.K X.L (w093574 X.F (C.w940468 A) (C.w940468 B))) = 1 := by
    have ht : Transcendental X.F (C.w940468 A) := C.w468393 (.inl A)
    rw [w567621 X.v911682 X.L ht]
    refine w365380.isPrimitive.w395458 w769371.isPrimitive.mem ?_
    rw [w769371.w463062]
    exact hB.w346957
  have w685657 := C.w228863 he hl
  have w944467 : (C.G A).natDegree = n := w685657.w284285.natDegree_eq.trans ((C.w821959 (.inl A)).trans (mul_one _))
  have w043789 : Function.Injective (mapRingHom (algebraMap R.w946951 X.v911682)) :=
    map_injective _ Subtype.val_injective
  obtain ⟨w234091, w091380⟩ := v760493.w598179 (R := R) w365380.coeff_mem
  obtain ⟨w924499, w297803⟩ := v760493.w598179 (R := R) w769371.coeff_mem
  have w853285 : w234091.map (mapRingHom R.w978319) = w929335 := by
    ext j i
    rw [v760493.w008500 w091380, w365380.w107218]
  have w388067 : w924499.map (mapRingHom R.w978319) = w664634 := by
    ext j i
    rw [v760493.w008500 w297803, w769371.w107218]
  have w085432 : w234091.Monic := monic_of_injective w043789 (w091380 ▸ w685657.w284285.monic.map _)
  have w462272 : w234091.natDegree = n := by
    rw [← natDegree_map_eq_of_injective w043789, w091380,
      natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.v911682).injective), w944467]
  have w371385 : w929335.natDegree = n := by rw [← w853285, w085432.natDegree_map, w462272]
  have w611733 : w664634.natDegree = n := by
    have e1 := hA.v416253
    have e2 := hB.v416253
    omega
  have w920755 : ∀ (c : s.σ.Γ) (Gc : R.w946951[X][Y]) (w400965 : (X.place l hl).w116844[X][Y]),
      Gc.map (mapRingHom (algebraMap R.w946951 X.v911682)) = (C.G c).map (mapRingHom (algebraMap X.F X.v911682)) →
      C.w781595 hl c e' w400965 → algebraMap X.K X.L (C.v969489 c) ∈ R.W ∧
        R.v711957 (algebraMap X.K X.L (C.v969489 c)) = aevalAeval (w125730 (w816767 e' (la c)))
          (w949413 (w816767 e' (la c))) (derivative (Gc.map (mapRingHom R.w978319))) := by
    intro c Gc w400965 w568790 rc
    have hd : (derivative Gc).map (mapRingHom (algebraMap R.w946951 X.v911682)) =
        (derivative (C.G c)).map (mapRingHom (algebraMap X.F X.v911682)) := by
      rw [← derivative_map, w568790, derivative_map]
    rw [w433795.v969489, v760493.w588838 hd, ← rc.w463062, ← rc.w596156,
      derivative_map]
    exact v760493.w296701 rc.isPrimitive.mem rc.w630078 _
  obtain ⟨w840784, w405000⟩ := w920755 A w234091 w929335 w091380 w365380
  obtain ⟨w386718, w638545⟩ := w920755 B w924499 w664634 w297803 w769371
  rw [w853285] at w405000
  rw [w388067] at w638545
  have w738766 : algebraMap X.K X.L (C.w167766 A B) ∈ R.W := by
    rw [w433795.w167766, map_mul, map_pow]
    exact mul_mem (pow_mem (w775088 0).1 _) w386718
  have w860678 : R.v711957 (algebraMap X.K X.L (C.w167766 A B)) =
      w984198 (w816767 e' (la B)) w664634 / w816767 e' (la A) 0 ^ n := by
    rw [w433795.w167766, map_mul, map_pow, v760493.w307955 (pow_mem (w775088 0).1 _) w386718,
      v760493.w953031, (w775088 0).2, w638545, w984198, w611733, div_pow]
    ring
  have hbound := C.w933101 A B
  obtain ⟨N, w936500, w597137⟩ := Frame.v024771.w165018 w685657.w284285 hbound.1
  rw [w944467] at w936500
  have w599284 : aevalAeval (C.w940468 A) (C.w225255 A) N = C.w167766 A B * C.v969489 A := w597137
  have hdisc := C.w837271 A B (N := N) ⟨w936500, w599284⟩
  have w493987 : ∀ j i, algebraMap X.F X.L ((N.coeff j).coeff i) ∈ R.W :=
    (w365380.w325691.w831128 w936500).1 (by rw [w599284, map_mul]; exact mul_mem w738766 w840784)
  obtain ⟨N', hN'⟩ := v760493.w598179 (R := R) w493987
  have w084605 : w984198 (w816767 e' (la B)) w664634 / w816767 e' (la A) 0 ^ n *
      aevalAeval (w125730 (w816767 e' (la A))) (w949413 (w816767 e' (la A))) (derivative w929335) =
      aevalAeval (w125730 (w816767 e' (la A))) (w949413 (w816767 e' (la A))) (N'.map (mapRingHom R.w978319)) := by
    have h3 : R.v711957 (algebraMap X.K X.L (aevalAeval (C.w940468 A) (C.w225255 A) N)) =
        aevalAeval (w125730 (w816767 e' (la A))) (w949413 (w816767 e' (la A))) (N'.map (mapRingHom R.w978319)) := by
      rw [v760493.w588838 hN', (v760493.w296701 w365380.isPrimitive.mem w365380.w630078 N').2,
        w365380.w463062, w365380.w596156]
    rw [← h3, w599284, map_mul, v760493.w307955 w738766 w840784, w860678, w405000]
  have w148249 : (N'.map (mapRingHom R.w978319)).natDegree ≤ n := by
    refine natDegree_map_le.trans ?_
    rw [← natDegree_map_eq_of_injective w043789, hN',
      natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.v911682).injective)]
    exact natDegree_le_of_degree_le w936500.le
  have w121225 := w685657.w584839 hbound.1 w738766
  have w893943 : ∀ i, (((C.w791278 A B).coeff 0).map (algebraMap X.F X.v911682)).coeff i ∈ R.w946951 := fun i => by
    rw [coeff_map, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact ((X.place l hl).liesOver _).2 (Frame.w896921 w121225 0 i)
  obtain ⟨c', hc', w421098⟩ := v760493.w812934 (R := R) w893943
  have hres : ∀ {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (P Q : S[X][Y]),
      (resultant P Q n n).map φ = resultant (P.map (mapRingHom φ)) (Q.map (mapRingHom φ)) n n := by
    intro S T _ _ φ P Q
    rw [resultant_map_map, coe_mapRingHom]
  have key : (-1) ^ n * c' * w650994 n w234091 = resultant w234091 N' n n := by
    apply map_injective (algebraMap R.w946951 X.v911682) Subtype.val_injective
    rw [hres, w091380, hN', ← hres, ← hdisc]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, hc', ← w274582,
      w091380]
    rfl
  have w405614 : (-1) ^ n * c'.map R.w978319 * w650994 n w929335 = resultant w929335 (N'.map (mapRingHom R.w978319)) n n := by
    have h := congrArg (Polynomial.map R.w978319) key
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, ← w274582,
      w853285, hres] at h
    rwa [w853285] at h
  obtain ⟨hc0, w744135, hcop⟩ := w788771.w928400 hA hB w371385 w365556 w148249 w084605 w405614
  have hlc : ((-1) ^ n * c'.map R.w978319).coeff (n * n) ≠ 0 := by
    rw [← w744135, coeff_natDegree]
    exact leadingCoeff_ne_zero.2 hc0
  have w868510 : R.w978319 (c'.coeff (n * n)) ≠ 0 := by
    have e1 : ((-1 : (X.place l hl).w116844[X]) ^ n) = Polynomial.C ((-1) ^ n) := by
      rw [map_pow, map_neg, map_one]
    rw [e1, coeff_C_mul, coeff_map] at hlc
    exact right_ne_zero_of_mul hlc
  have hunit := v760493.w878708 w868510
  have w409072 : algebraMap X.F X.v911682 (((C.w791278 A B).coeff 0).coeff (n * n)) = (c'.coeff (n * n) : X.v911682) := by
    have h := congrArg (fun p => p.coeff (n * n)) hc'
    simp only [coeff_map] at h
    exact h.symm
  have w135205 : (c'.coeff (n * n) : X.v911682) ≠ 0 := fun h =>
    w868510 (by rw [show c'.coeff (n * n) = 0 from Subtype.ext h, map_zero])
  have w777082 : ((C.w791278 A B).coeff 0).coeff (n * n) ≠ 0 := fun h => w135205 (by rw [← w409072, h, map_zero])
  have w380985 : ((C.w791278 A B).coeff 0).natDegree ≤ n * n := by
    have h := hbound.w470994 0
    have hη : (C.v761929 (.inl A)).v838020 = n := (C.w821959 (.inl A)).trans (mul_one _)
    rwa [hη, Nat.sub_zero] at h
  obtain ⟨v, w573381⟩ : ∃ v : R.w946951, v * c'.coeff (n * n) = 1 := ⟨_, hunit.val_inv_mul⟩
  have hm : (Polynomial.C v * c').Monic := by
    refine monic_of_natDegree_le_of_coeff_eq_one (n * n) (natDegree_C_mul_le _ _ |>.trans ?_) (by rw [coeff_C_mul, w573381])
    rw [w421098]
    exact natDegree_map_le.trans w380985
  refine ⟨⟨?_, natDegree_C_mul_le _ _ |>.trans w380985⟩, ⟨Polynomial.C v * c', w650994 n w234091, hm, ?_, ?_, ?_⟩,
    fun j => (w775088 j).1, w012822, w624778⟩
  · show (Polynomial.C (((C.w791278 A B).coeff 0).coeff (n * n))⁻¹ * (C.w791278 A B).coeff 0).coeff (n * n) = 1
    rw [coeff_C_mul, inv_mul_cancel₀ w777082]
  · refine w596607 R.w978319 (fun a ha => v760493.w878708 ha) hm ?_
    rw [Polynomial.map_mul, map_C, ← w274582, w853285]
    have hu' : IsUnit (R.w978319 v) := IsUnit.of_mul_eq_one _ (by rw [← map_mul, w573381, map_one])
    rw [isCoprime_mul_unit_left_left (isUnit_C.2 hu')]
    exact hcop.of_mul_left_right
  · show (Polynomial.C v * c').map _ =
      (Polynomial.C (((C.w791278 A B).coeff 0).coeff (n * n))⁻¹ * (C.w791278 A B).coeff 0).map _
    rw [Polynomial.map_mul, map_C, hc', Polynomial.map_mul, map_C, map_inv₀, w409072]
    congr 2
    refine eq_inv_of_mul_eq_one_left ?_
    exact congrArg Subtype.val w573381
  · rw [← w274582, w091380, w274582]

end w433795

end w439130.w250134

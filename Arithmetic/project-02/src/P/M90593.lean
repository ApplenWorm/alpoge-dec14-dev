module
public import P.M27813
public import P.M35832
public import P.M53012
public import P.M53075
public import P.M83552

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace w433795

variable {s : w119141} {d : ℕ} {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
  {e : Fin (w738265 s.σ.g d) → X.K} (C : w433795 la X e) (A B : s.σ.Γ) {num den : X.F[X][Y]}
  (hnum : C.w169129 A num (C.w975593 A B 1 * C.v969489 A))
  (hden : C.w169129 A den (C.w975593 A B 0 * C.v969489 A))
include hnum hden

omit hnum hden in
private theorem w521759 : w093574 X.F (C.w940468 A) (C.w940468 B) ≠ 0 := by
  have hA' := ((C.w400542 A).w342427).transcendental
  have hA := w798476 X.v911682 X.L hA'
  have hB := w798476 X.v911682 X.L ((C.w400542 B).w342427).transcendental
  intro h0
  have h1 := w534764 hA hB (algebraMap X.K X.L (C.w940468 A))
  rw [w853243 hA, ← w567621 X.v911682 X.L hA', h0, map_zero, zero_mul] at h1
  exact one_ne_zero h1
theorem w278009 :
    aevalAeval (C.w940468 A) (C.w225255 A) (w134753 (C.G A) den num) =
      C.v969489 A * (C.w975593 A B 0 * C.v969489 A) ^ 2 * w093574 X.F (C.w940468 A) (C.w940468 B) := by
  have hp := (C.w400542 A).w342427
  have hd : w093574 X.F (C.w940468 A) (C.w940468 A) = 1 :=
    v760493.w317893 X.v911682 X.L hp.transcendental
  have w197245 (u : X.F[X][Y]) : aevalAeval (C.w940468 A) (C.w225255 A) (w076590 (C.G A) u) =
      C.v969489 A * w093574 X.F (C.w940468 A) (aevalAeval (C.w940468 A) (C.w225255 A) u) := by
    simpa [hd] using w702420 (w093574 X.F (C.w940468 A)) hp.aeval_eq_zero u
  obtain ⟨w671926, hP, -⟩ := (C.w400542 A).v915263
  obtain ⟨hB0, -, -⟩ := (C.w400542 B).v915263
  have hq : aevalAeval (C.w940468 A) (C.w225255 A) num =
      C.w940468 B * aevalAeval (C.w940468 A) (C.w225255 A) den := by
    rw [hnum.eq, hden.eq]
    simp only [w975593, w940468, w125730]
    field_simp
  simp only [w134753, map_sub, map_mul, w197245]
  rw [← hden.eq, hq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem w834958 : aevalAeval (C.w940468 A) (C.w225255 A) (w134753 (C.G A) den num) ≠ 0 := by
  obtain ⟨w671926, hP, -⟩ := (C.w400542 A).v915263
  obtain ⟨hB0, -, -⟩ := (C.w400542 B).v915263
  rw [C.w278009 A B hnum hden]
  refine mul_ne_zero (mul_ne_zero hP (pow_ne_zero _ (mul_ne_zero ?_ hP))) (C.w521759 A B)
  simp only [w975593]
  exact div_ne_zero hB0 w671926

omit hnum hden in
private theorem w034843 {P : v921748 X.v911682 X.L} {t : X.L} (ht : P.1 t ≤ 1) (q : X.F[X]) :
    P.1 (aeval t q) ≤ 1 := by
  rw [← aeval_map_algebraMap X.v911682]
  exact w814209 P ht _

omit hnum hden in
private theorem w667350 (P : v921748 X.v911682 X.L) {c : X.F} (hc : c ≠ 0) :
    P.1 (algebraMap X.F X.L c) = 1 := by
  have h0 : algebraMap X.F X.L c ≠ 0 := (_root_.map_ne_zero _).2 hc
  rw [P.w719894 h0, IsScalarTower.algebraMap_apply X.F X.v911682 X.L, P.w621130, neg_zero, WithZero.exp_zero]

private theorem w551858 (hlc : C.w829919 A B ≠ 0) :
    (C.v761929 (.inl A)).v024771 (aeval (C.w940468 A) ((C.w739387 A * C.w778860 A B) ^ (s.w441915 - 1)) /
      aevalAeval (C.w940468 A) (C.w225255 A) (w134753 (C.G A) den num)) := by
  have hA : w788771 _ _ _ := C.w400542 A
  have hB : w788771 _ _ _ := C.w400542 B
  have w840784 := (C.w400542 A).w342427
  have hg := s.σ.two_le
  have hinj := map_injective _ (algebraMap X.F X.v911682).injective
  have hnA : ((C.G A).map (mapRingHom (algebraMap X.F X.v911682))).natDegree = s.σ.w095456 := by
    rw [natDegree_map_eq_of_injective hinj, (C.w400542 A).v416253 hg]
    rfl
  have hn1 : 1 ≤ s.σ.w095456 := by simp only [v088177.w095456]; omega
  have w632629 := C.w834958 A B hnum hden
  set J := aevalAeval (C.w940468 A) (C.w225255 A) (w134753 (C.G A) den num) with w513829
  have hxA : algebraMap X.K X.L (C.w940468 A) = w125730 fun i => algebraMap X.K X.L (w816767 e (la A) i) :=
    map_div₀ _ _ _
  have hyA : algebraMap X.K X.L (C.w225255 A) = w949413 fun i => algebraMap X.K X.L (w816767 e (la A) i) :=
    map_div₀ _ _ _
  have hxB : algebraMap X.K X.L (C.w940468 B) = w125730 fun i => algebraMap X.K X.L (w816767 e (la B) i) :=
    map_div₀ _ _ _
  have w107972 (q : X.F[X][Y]) : algebraMap X.K X.L (aevalAeval (C.w940468 A) (C.w225255 A) q) =
      aevalAeval (w125730 fun i => algebraMap X.K X.L (w816767 e (la A) i))
        (w949413 fun i => algebraMap X.K X.L (w816767 e (la A) i)) (q.map (mapRingHom (algebraMap X.F X.v911682))) := by
    rw [v760493.w381020, hxA, hyA, v760493.w813183]
  have w920755 (q : X.F[X]) : algebraMap X.K X.L (aeval (C.w940468 A) q) =
      aeval (w125730 fun i => algebraMap X.K X.L (w816767 e (la A) i)) q := by
    rw [← hxA, aeval_algebraMap_apply]
  refine w367191 X.v911682 X.L w840784.transcendental fun P hP => ?_
  have hx : P.1 (w125730 fun i => algebraMap X.K X.L (w816767 e (la A) i)) ≤ 1 := by
    rw [← hxA, ← v921748.w866371]
    exact hP
  have he : s.w441915 - 1 ≠ 0 := by
    simp only [w119141.w441915]
    have := Nat.one_le_pow 2 _ hn1
    omega
  rw [map_pow]
  rcases eq_or_ne (aeval (C.w940468 A) (C.w739387 A * C.w778860 A B)) 0 with h0 | h0
  · rw [h0, zero_pow he, zero_div, map_zero]
    simp [v921748.v121985]
  have w588781 : algebraMap X.K X.L J ≠ 0 := (_root_.map_ne_zero _).2 w632629
  have w918091 : algebraMap X.K X.L (aeval (C.w940468 A) (C.w739387 A * C.w778860 A B)) ≠ 0 :=
    (_root_.map_ne_zero _).2 h0
  rw [map_div₀, map_pow, v921748.w620740 P (pow_ne_zero _ w918091) w588781, v921748.v182947]
  have ha : 0 ≤ P.v121985 (algebraMap X.K X.L (aeval (C.w940468 A) (C.w739387 A * C.w778860 A B))) := by
    rw [v921748.w866371, w920755]
    exact w034843 hx _
  have w815212 : P.v121985 (algebraMap X.K X.L J) ≤
      (s.w441915 - 1 : ℕ) * P.v121985 (algebraMap X.K X.L (aeval (C.w940468 A) (C.w739387 A * C.w778860 A B))) := by
    rcases ha.eq_or_lt with ha0 | w350689
    · have hsplit : algebraMap X.K X.L (aeval (C.w940468 A) (C.w739387 A * C.w778860 A B)) =
          algebraMap X.K X.L (aeval (C.w940468 A) (C.w739387 A)) *
            algebraMap X.K X.L (aeval (C.w940468 A) (C.w778860 A B)) := by
        rw [map_mul, map_mul]
      rw [hsplit] at w918091
      have hr0 := left_ne_zero_of_mul w918091
      have hm0 := right_ne_zero_of_mul w918091
      have w858070 : 0 ≤ P.v121985 (algebraMap X.K X.L (aeval (C.w940468 A) (C.w739387 A))) := by
        rw [v921748.w866371, w920755]
        exact w034843 hx _
      have w542088 : 0 ≤ P.v121985 (algebraMap X.K X.L (aeval (C.w940468 A) (C.w778860 A B))) := by
        rw [v921748.w866371, w920755]
        exact w034843 hx _
      have hsum := ha0
      rw [hsplit, P.v232594 hr0 hm0] at hsum
      have hr1 : P.1 (algebraMap X.K X.L (aeval (C.w940468 A) (C.w739387 A))) = 1 := by
        rw [P.w719894 hr0, show P.v121985 (algebraMap X.K X.L (aeval (C.w940468 A) (C.w739387 A))) = 0 by omega, neg_zero,
          WithZero.exp_zero]
      have hm1 : P.1 (algebraMap X.K X.L (aeval (C.w940468 A) (C.w778860 A B))) = 1 := by
        rw [P.w719894 hm0, show P.v121985 (algebraMap X.K X.L (aeval (C.w940468 A) (C.w778860 A B))) = 0 by omega,
          neg_zero, WithZero.exp_zero]
      have hgA : w966096 (w125730 fun i => algebraMap X.K X.L (w816767 e (la A) i))
          (w949413 fun i => algebraMap X.K X.L (w816767 e (la A) i))
          ((C.G A).map (mapRingHom (algebraMap X.F X.v911682))) P := by
        refine hA.w284285.w870109 hx ?_
        rw [hnA, w274582, aeval_map_algebraMap, ← w920755]
        exact hr1
      have hχ : aevalAeval (C.w940468 A) (C.w167766 A B) (C.w791278 A B) = 0 :=
        (C.w933101 A B).1.w140837
      have hχ' : aevalAeval (w125730 fun i => algebraMap X.K X.L (w816767 e (la A) i))
          (algebraMap X.K X.L (C.w167766 A B))
          ((C.w791278 A B).map (mapRingHom (algebraMap X.F X.v911682))) = 0 := by
        rw [v760493.w813183, ← hxA, ← v760493.w381020, hχ, map_zero]
      have w295639 := ((C.v761929 (.inl A)).w802296 (C.w167766 A B)).map (mapRingHom (algebraMap X.F X.v911682))
      have hlm : algebraMap X.K X.L (aeval (C.w940468 A) (C.w778860 A B)) =
          algebraMap X.F X.L (C.w829919 A B) * algebraMap X.K X.L (aeval (C.w940468 A) ((C.w791278 A B).coeff 0)) := by
        show algebraMap X.K X.L (aeval (C.w940468 A) (Polynomial.C (C.w829919 A B) * (C.w791278 A B).coeff 0)) = _
        rw [map_mul, aeval_C, map_mul, ← IsScalarTower.algebraMap_apply]
      rw [hlm, map_mul, w667350 P hlc, one_mul] at hm1
      have hconst : P.1 (aeval (w125730 fun i => algebraMap X.K X.L (w816767 e (la A) i))
          (((C.w791278 A B).map (mapRingHom (algebraMap X.F X.v911682))).coeff 0)) = 1 := by
        rw [coeff_map, coe_mapRingHom, aeval_map_algebraMap, ← w920755]
        exact hm1
      have hunit := w701126 w295639 hχ' hx hconst
      rw [C.w434100 A B] at hunit
      have hgB := (hA.w759398 hB hnA hx).1 hunit
      have hW := w182260 hA hB hgA hgB
      have w353089 : algebraMap X.K X.L J = aevalAeval (w125730 fun i => algebraMap X.K X.L (w816767 e (la A) i))
          (w949413 fun i => algebraMap X.K X.L (w816767 e (la A) i))
          (derivative ((C.G A).map (mapRingHom (algebraMap X.F X.v911682)))) *
          ((algebraMap X.K X.L (w816767 e (la B) 0) / algebraMap X.K X.L (w816767 e (la A) 0)) *
            aevalAeval (w125730 fun i => algebraMap X.K X.L (w816767 e (la A) i))
              (w949413 fun i => algebraMap X.K X.L (w816767 e (la A) i))
              (derivative ((C.G A).map (mapRingHom (algebraMap X.F X.v911682))))) ^ 2 *
          w093574 X.v911682 (w125730 fun i => algebraMap X.K X.L (w816767 e (la A) i))
            (w125730 fun i => algebraMap X.K X.L (w816767 e (la B) i)) := by
        rw [w513829, C.w278009 A B hnum hden, map_mul, map_mul, map_pow, map_mul,
          w567621 X.v911682 X.L w840784.transcendental, hxA, hxB, derivative_map, ← w107972, w975593, map_div₀]
      have w001524 : P.v121985 (algebraMap X.K X.L J) = 0 := by
        rw [v921748.v121985, w353089, hW, WithZero.log_one, neg_zero]
      rw [w001524, ← ha0, mul_zero]
    · have w070265 : w856334 s.σ.w095456 den := by
        obtain ⟨N, hN, hT⟩ := C.w260778 A B 0
        rwa [w169129.v633342 C A hden hN]
      have w815254 : w856334 s.σ.w095456 num := by
        obtain ⟨N, hN, hT⟩ := C.w260778 A B 1
        rwa [w169129.v633342 C A hnum hN]
      have hW := w856334.w134753 ((C.w400542 A).w641877 hg) w070265 w815254
      have w353089 := w107972 (w134753 (C.G A) den num)
      rw [← w513829] at w353089
      have hle := w740010 hA.transcendental hA.w698734
        (hW.map (algebraMap X.F X.v911682)) (w353089 ▸ w588781) P
      rw [← w353089, ← hA.w284285.natDegree_eq, hnA] at hle
      have hpp : ((s.w441915 - 1 : ℕ) : ℤ) = 4 * (s.σ.w095456 : ℤ) ^ 2 - 1 := by
        simp only [w119141.w441915]
        have := Nat.one_le_pow 2 _ hn1
        push_cast [Nat.cast_sub (by omega : 1 ≤ 4 * s.σ.w095456 ^ 2)]
        ring
      rw [hpp]
      have w258206 : (1 : ℤ) ≤ s.σ.w095456 := by exact_mod_cast hn1
      rw [show (8 * s.σ.g - 8 : ℕ) = s.σ.w095456 from rfl] at hle
      push_cast at hle
      have w440422 : 1 ≤ P.v121985 (algebraMap X.K X.L (aeval (C.w940468 A) (C.w739387 A * C.w778860 A B))) := w350689
      have hm := mul_le_mul_of_nonneg_left w440422 (show (0 : ℤ) ≤ 4 * (s.σ.w095456 : ℤ) ^ 2 - 1 by nlinarith)
      nlinarith
  linarith

theorem w294530 (hlc : C.w829919 A B ≠ 0) :
    ∃ U, C.w169129 A U (aeval (C.w940468 A) (C.w739387 A ^ s.w441915 * C.w778860 A B ^ s.w441915) /
      aevalAeval (C.w940468 A) (C.w225255 A) (w134753 (C.G A) den num)) := by
  have w840784 := (C.w400542 A).w342427
  have hn := (C.w400542 A).v416253 s.σ.two_le
  have hn1 : 1 ≤ s.σ.w095456 := by have := s.σ.two_le; simp only [v088177.w095456]; omega
  obtain ⟨N, -, hN⟩ := Frame.v024771.w165018 (η := C.v761929 (.inl A)) (y := C.w225255 A)
    (G := C.G A) w840784 (C.w551858 A B hnum hden hlc)
  obtain ⟨U', V, hUV⟩ := w570018 (G := C.G A) (n := s.σ.w095456) (by omega) hn.le
  refine ⟨(N * V * Polynomial.C (C.w778860 A B)) %ₘ C.G A, ?_⟩
  convert C.w612811 A (N * V * Polynomial.C (C.w778860 A B)) using 1
  have hUV' := congrArg (aevalAeval (C.w940468 A) (C.w225255 A)) hUV
  rw [map_add, map_mul, map_mul, w840784.aeval_eq_zero, zero_mul, zero_add, aevalAeval_C] at hUV'
  change aevalAeval (C.w940468 A) (C.w225255 A) N = _ * C.v969489 A at hN
  obtain ⟨q, hq⟩ : ∃ q, s.w441915 = q + 1 := ⟨s.w441915 - 1, by
    simp only [w119141.w441915]; have := Nat.one_le_pow 2 _ hn1; omega⟩
  have hd : aeval (C.w940468 A) (C.w739387 A) = C.v969489 A * aevalAeval (C.w940468 A) (C.w225255 A) V := hUV'.symm
  rw [map_mul (aevalAeval _ _) (N * V), map_mul (aevalAeval _ _) N V, aevalAeval_C, hN, hq, Nat.add_sub_cancel]
  simp only [map_mul, map_pow, hd]
  ring


end w433795

end w439130.w250134

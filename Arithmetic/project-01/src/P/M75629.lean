module
public import P.M07693

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

private theorem w278991 {σ R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) : (map φ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset φ p)

private theorem w071640 {σ R S : Type} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {p : MvPolynomial σ R} {y : σ} {d : ℕ} (hd : 0 < d) (hp : p.degreeOf y < d) :
    (map φ p).degreeOf y < d := by
  rw [degreeOf_lt_iff hd] at hp ⊢
  exact fun m hm => hp m (support_map_subset φ p hm)

private theorem w227571 {σ R : Type} [CommRing R] (x : σ)
    (p h : MvPolynomial σ R) (hx : x ∉ h.vars) : h.totalDegree ≤ (p * X x - h).totalDegree := by
  classical
  refine Finset.sup_le fun m hm => le_totalDegree ?_
  have hm0 : m x = 0 := mem_support_notMem_vars_zero hm hx
  rw [mem_support_iff, coeff_sub, coeff_mul_X']
  simpa [hm0] using mem_support_iff.mp hm

private theorem w014352 {σ K S : Type} [Field K] [Field S] [Algebra K S] (x : σ → S)
    (p : MvPolynomial σ ℤ) : aeval x (map (Int.castRingHom K) p) = aeval x p := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

private theorem w890442 {σ R : Type} [CommSemiring R] {p : MvPolynomial σ R}
    {b : ℕ} (k : ℕ) (hp : p.totalDegree ≤ b) : (p ^ k).totalDegree ≤ k * b :=
  (totalDegree_pow p k).trans (Nat.mul_le_mul_left k hp)

private theorem w754628 (k e m s N : ℕ) (w844260 : k + (e + m + 1) = N) :
    k * s + e * s + m * s + e * (s + 1) ≤ 8 * (s + 2) * N ∧
      k * s + e * s + m * s + e * s + (m + 1) * (s + 1) ≤ 8 * (s + 2) * N := by
  subst w844260
  constructor <;> nlinarith [Nat.zero_le (s * k), Nat.zero_le (s * e), Nat.zero_le (s * m)]

theorem w186799 : w569825 := by
  intro w149453 w086434 w873243 ι _ _ V s hprim hsize K _ f hf
  obtain ⟨P⟩ := hprim
  obtain ⟨-, w572590, w779334, -⟩ := hsize
  obtain ⟨D, hD⟩ : ∃ D, map (Int.castRingHom K) V.Δ = D := ⟨_, rfl⟩
  simp only [hD, w708422, w047453]
  set n := f.totalDegree with hn
  set N := (s + 2) ^ 2 * (n + 1) with hN
  by_cases hD0 : D = 0
  · refine ⟨0, fun i => by simp, ?_⟩
    rw [hD0, zero_pow (by positivity), zero_mul]
    simp
  have w797783 : D.totalDegree ≤ s := hD ▸ (w278991 _ _).trans w779334
  obtain ⟨α, hα⟩ := P.w555777
  obtain ⟨β, hβ⟩ := P.w856439
  set a := map (Int.castRingHom K) P.leading with ha
  set δ := map (Int.castRingHom K) P.denominator with hδ
  set α' := map (Int.castRingHom K) α with hα'
  set β' := map (Int.castRingHom K) β with hβ'
  have w838079 : D = a * α' := by rw [← hD, hα, map_mul]
  have w826361 : D = δ * β' := by rw [← hD, hβ, map_mul]
  have w246921 : a.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨α', w838079⟩ hD0).trans w797783
  have w006097 : δ.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨β', w826361⟩ hD0).trans w797783
  have w291841 : α'.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨a, by rw [w838079, mul_comm]⟩ hD0).trans w797783
  have w765944 : β'.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨δ, by rw [w826361, mul_comm]⟩ hD0).trans w797783
  set X' := V.dependent.erase P.w719260 with hX'
  set num : ι → MvPolynomial ι K := fun x => map (Int.castRingHom K) (P.w374670 x) with hnum
  have w396306 : ∀ x ∈ X', ∀ v ∈ (num x).vars, v ∉ V.dependent ∨ v = P.w719260 := fun x hx v w573381 =>
    P.w674642 x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx) v (vars_map _ _ w573381)
  have w636632 : ∀ x (hx : x ∈ X'),
      map (Int.castRingHom K) (V.eqn ⟨x, Finset.mem_of_mem_erase hx⟩) = δ * X x - num x := by
    intro x hx
    rw [P.w534404 ⟨x, Finset.mem_of_mem_erase hx⟩ (Finset.ne_of_mem_erase hx)]
    simp [hδ, hnum]
  have w527969 : ∀ v ∈ δ.vars, v ∉ X' := fun v w573381 w992246 =>
    P.w131410 v (vars_map _ _ w573381) (Finset.mem_of_mem_erase w992246)
  have w814693 : ∀ x ∈ X', ∀ v ∈ (num x).vars, v ∉ X' := by
    intro x hx v w573381 w992246
    rcases w396306 x hx v w573381 with h | h
    · exact h (Finset.mem_of_mem_erase w992246)
    · exact Finset.ne_of_mem_erase w992246 h
  have w841363 : ∀ x ∈ X', (num x).totalDegree ≤ s := by
    intro x hx
    have hxv : x ∉ (num x).vars := fun w573381 => by
      rcases w396306 x hx x w573381 with h | h
      · exact h (Finset.mem_of_mem_erase hx)
      · exact Finset.ne_of_mem_erase hx h
    calc (num x).totalDegree ≤ (δ * X x - num x).totalDegree :=
          w227571 x δ (num x) hxv
      _ = (map (Int.castRingHom K) (V.eqn ⟨x, Finset.mem_of_mem_erase hx⟩)).totalDegree := by
          rw [w636632 x hx]
      _ ≤ s := (w278991 _ _).trans (w572590 _).1
  obtain ⟨q₁, e, w323129, w201338, w671243, w577106⟩ :=
    w149453 ι K X' δ num s w527969 w814693 w006097 w841363 (D * f)
  set R₀ := map (Int.castRingHom K) P.remainder with hR₀
  have w453590 : map (Int.castRingHom K) (V.eqn ⟨P.w719260, P.w030057⟩) =
      a * X P.w719260 ^ P.degree + R₀ := by
    rw [P.w108578]
    simp [ha, hR₀]
  have w944467 : (a * X P.w719260 ^ P.degree + R₀).totalDegree ≤ s :=
    w453590 ▸ (w278991 _ _).trans (w572590 _).1
  have hav : ∀ v ∈ a.vars, v ≠ P.w719260 := fun v w573381 hvt =>
    P.w035393 v (vars_map _ _ w573381) (hvt ▸ P.w030057)
  obtain ⟨Q, r, w669174, w547085, w382668, -, -, w908532⟩ :=
    w086434 ι K P.w719260 a R₀ P.degree s (w071640 _ P.degree_pos P.w768566)
      hav w246921 w944467 q₁
  have hr0 : r = 0 := by
    refine w873243 ι V P K r ?_ w547085 (by rw [hD]; exact hD0) ?_
    · intro v w573381
      rcases w908532 v w573381 with w573381 | w573381
      · by_cases w624778 : v ∈ V.dependent
        · by_cases hvt : v = P.w719260
          · exact Or.inr hvt
          · exact absurd (Finset.mem_erase.mpr ⟨hvt, w624778⟩) (w323129 v w573381)
        · exact Or.inl w624778
      · rw [← w453590] at w573381
        exact P.w271371 v (vars_map _ _ w573381)
    · intro S _ _ x hx
      have w860779 : aeval x (a * X P.w719260 ^ P.degree + R₀) = 0 := by
        rw [← w453590, w014352]
        exact hx _
      have hsum : aeval x (∑ z ∈ X', e z * (δ * X z - num z)) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun z hz => ?_
        rw [map_mul, ← w636632 z hz, w014352, hx, mul_zero]
      have hq : aeval x (D * f) = 0 := by
        by_cases w252782 : aeval x V.Δ = 0
        · rw [map_mul, ← hD, w014352, w252782, zero_mul]
        · rw [map_mul, hf S x hx w252782, mul_zero]
      have hq₁ : q₁ = δ ^ (D * f).totalDegree * (D * f) - ∑ z ∈ X', e z * (δ * X z - num z) := by
        rw [← w577106]
        ring
      have w383687 : aeval x q₁ = 0 := by
        rw [hq₁, map_sub, map_mul, hq, hsum, mul_zero, sub_zero]
      have hr : r = a ^ (q₁.totalDegree + 1) * q₁ - Q * (a * X P.w719260 ^ P.degree + R₀) := by
        rw [w669174]
        ring
      rw [hr, map_sub, map_mul, map_mul, w383687, w860779, mul_zero, mul_zero, sub_zero]
  set m := (D * f).totalDegree with hm
  set w221971 := q₁.totalDegree + 1 with hee
  have w542088 : m ≤ s + n := (totalDegree_mul D f).trans (Nat.add_le_add_right w797783 _)
  have w118023 : w221971 ≤ m * (s + 1) + 1 := Nat.add_le_add_right w201338 1
  have hbound : w221971 + m + 1 ≤ N := by
    have h1 := Nat.mul_le_mul_right (s + 2) w542088
    rw [hN]
    nlinarith [Nat.zero_le (s * n)]
  set k := N - (w221971 + m + 1) with hk
  have w844260 : k + (w221971 + m + 1) = N := Nat.sub_add_cancel hbound
  let c : V.dependent → MvPolynomial ι K := fun i =>
    if (i : ι) = P.w719260 then D ^ k * α' ^ w221971 * β' ^ m * Q
    else D ^ k * α' ^ w221971 * β' ^ m * a ^ w221971 * e i
  refine ⟨c, ?_, ?_⟩
  · intro i
    have w732115 := w890442 k w797783
    have w788820 := w890442 w221971 w291841
    have w116073 := w890442 m w765944
    have hae := w890442 w221971 w246921
    have h3 : (D ^ k * α' ^ w221971 * β' ^ m).totalDegree ≤ k * s + w221971 * s + m * s :=
      (totalDegree_mul _ _).trans (Nat.add_le_add
        ((totalDegree_mul _ _).trans (Nat.add_le_add w732115 w788820)) w116073)
    have hA := w754628 k w221971 m s N w844260
    have w376869 : 8 * (s + 2) ^ 3 * (n + 1) = 8 * (s + 2) * N := by rw [hN]; ring
    rw [w376869]
    simp only [c]
    split_ifs
    · have hQ : Q.totalDegree ≤ w221971 * (s + 1) := w382668
      calc (D ^ k * α' ^ w221971 * β' ^ m * Q).totalDegree ≤ k * s + w221971 * s + m * s + w221971 * (s + 1) :=
            (totalDegree_mul _ _).trans (Nat.add_le_add h3 hQ)
        _ ≤ 8 * (s + 2) * N := hA.1
    · calc (D ^ k * α' ^ w221971 * β' ^ m * a ^ w221971 * e i).totalDegree
            ≤ k * s + w221971 * s + m * s + w221971 * s + (m + 1) * (s + 1) :=
            (totalDegree_mul _ _).trans (Nat.add_le_add
              ((totalDegree_mul _ _).trans (Nat.add_le_add h3 hae)) (w671243 _))
        _ ≤ 8 * (s + 2) * N := hA.2
  · let F : ι → MvPolynomial ι K := fun z =>
      if hz : z ∈ V.dependent then c ⟨z, hz⟩ * map (Int.castRingHom K) (V.eqn ⟨z, hz⟩) else 0
    have hF : ∑ i, c i * map (Int.castRingHom K) (V.eqn i) = ∑ z ∈ V.dependent, F z := by
      rw [← Finset.sum_coe_sort V.dependent F]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [F, i.2, ↓reduceDIte]
    have w261015 : F P.w719260 = D ^ k * α' ^ w221971 * β' ^ m * Q * (a * X P.w719260 ^ P.degree + R₀) := by
      simp only [F, P.w030057, ↓reduceDIte, c, ↓reduceIte, w453590]
    have w644548 : ∀ z ∈ X', F z = D ^ k * α' ^ w221971 * β' ^ m * a ^ w221971 * (e z * (δ * X z - num z)) := by
      intro z hz
      simp only [F, Finset.mem_of_mem_erase hz, ↓reduceDIte, c, Finset.ne_of_mem_erase hz,
        ↓reduceIte, w636632 z hz]
      ring
    rw [hF, ← Finset.add_sum_erase _ _ P.w030057, w261015, Finset.sum_congr rfl w644548,
      ← Finset.mul_sum, ← w577106]
    have w739702 : D ^ w221971 = a ^ w221971 * α' ^ w221971 := by rw [w838079, mul_pow]
    have w866059 : D ^ m = δ ^ m * β' ^ m := by rw [w826361, mul_pow]
    have w744640 : a ^ w221971 * q₁ = Q * (a * X P.w719260 ^ P.degree + R₀) := by
      rw [hee, w669174, hr0, add_zero]
    rw [← w844260, pow_add, pow_add, pow_add, pow_one, w739702, w866059]
    linear_combination (D ^ k * α' ^ w221971 * β' ^ m) * w744640

end w439130.w611278

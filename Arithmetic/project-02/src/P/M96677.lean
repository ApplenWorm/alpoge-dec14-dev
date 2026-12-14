import P.M83913

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w439130.w705092.w541206.v476208

open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

private theorem w266864 (C : w569116 R g) : C.map (RingHom.id R) = C := by
  cases C with
  | mk w658876 f =>
    simp only [w569116.map, w569116.mk.injEq, true_and]
    funext j
    ext n
    simp

private theorem w178021 {R' : Type} [CommRing R'] (C : w569116 R g) (ρ : R →+* R') (b : Fin (2 * g) → R) :
    (C.v688623 b).map ρ = (C.map ρ).v688623 (ρ ∘ b) := by
  ext n
  simp [w569116.v688623, w569116.map, HahnSeries.coeff_sum]

private theorem w965499 {R' : Type} [CommRing R'] (C : w569116 R g) (ρ : R →+* R') (h : ℕ) :
    (C.map ρ).v294300 h = ρ (C.v294300 h) := rfl

private theorem w302135 {R' : Type} [CommRing R'] (C : w569116 R g) (ρ : R →+* R')
    (Φ : R⸨X⸩ → R⸨X⸩) (Φ' : R'⸨X⸩ → R'⸨X⸩) (hΦ : ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) (S : Finset ℕ) :
    (C.map ρ).w635591 Φ' S = ρ (C.w635591 Φ S) := by
  unfold w569116.w635591
  rw [RingHom.map_det]
  congr 1
  ext a c
  simp [w569116.map, hΦ]

private theorem w367028 (C : w569116 R g) (hC : C.v225906) (j i : ℕ) (hi : i ∉ C.w658876) :
    (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
  by_cases hj : j ∈ C.w658876
  · have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [hC.zero j hj, hij]
  · exact hC.w730648 j hj i hi

private theorem w466052 (C : w569116 R g) (hC : C.v225906) (b : Fin (2 * g) → R) (i : ℕ)
    (hi : i ∉ C.w658876) :
    (C.v688623 b).coeff (-(i : ℤ)) = (if i = 2 * g then 1 else 0) + ∑ h : Fin (2 * g), b h * if i = h.1 then 1 else 0 := by
  simp only [w569116.v688623, HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul,
    w367028 C hC _ i hi]

private theorem w151332 (C : w569116 R g) (hC : C.v225906) (i : ℕ) (hi : 2 * g ≤ i) : i ∉ C.w658876 :=
  fun h => absurd (hC.range i h).2 (not_lt.mpr hi)

private theorem w551201 (C : w569116 R g) (hC : C.v225906) (b : Fin (2 * g) → R) : w371391 (2 * g) (C.v688623 b) := by
  refine ⟨?_, fun n hn => ?_⟩
  · rw [w466052 C hC b _ (w151332 C hC _ le_rfl)]
    rw [Finset.sum_eq_zero (fun h _ => by simp [show 2 * g ≠ h.1 by omega]), add_zero]
    simp
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
    have hi : 2 * g < i := by omega
    rw [w466052 C hC b _ (w151332 C hC _ hi.le),
      Finset.sum_eq_zero (fun h _ => by simp [show i ≠ h.1 by omega]), add_zero]
    simp [show i ≠ 2 * g by omega]

private theorem w390923 (C : w569116 R g) (hC : C.v225906) (b : Fin (2 * g) → R) (h : Fin (2 * g))
    (hh : h.1 ∉ C.w658876) : (C.v688623 b).coeff (-(h.1 : ℤ)) = b h := by
  rw [w466052 C hC b _ hh]
  simp [show h.1 ≠ 2 * g by omega, Fin.val_inj]

private theorem w620428 (hg : 0 < g) (hs : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  refine isUnit_of_dvd_unit ?_ hs
  exact Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) (by
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _))

private theorem w202977 (w930249 : v754175) (w628867 : w753846) (C C₁ C₂ : w569116 R g)
    (hg : 0 < g) (hs : IsUnit (small g : R)) (hC : C.v225906) (b β : Fin (2 * g) → R)
    (h₁ : C.w864198 C.w658876 b C₁) (h₂ : C₁.w864198 C.w658876 β C₂) (I : Ideal R) (hβ : ∀ h, β h ∈ I) :
    ∃ b', C.w864198 C.w658876 b' C₂ ∧ ∀ h, b' h - b h ∈ I := by
  obtain ⟨w055743, hC₁, hg₁, Φ₁, ⟨hΦ₁, hr₁⟩, hf₁⟩ := h₁
  obtain ⟨w814361, hC₂, hg₂, Φ₂, ⟨hΦ₂, hr₂⟩, hf₂⟩ := h₂
  have hΨ : w575226 1 (Φ₁.trans Φ₂) := by
    simpa using (((w930249.w700253 R).2 1).2 Φ₁ hΦ₁).2.1 1 Φ₂ hΦ₂
  have hiso : C.ring.map ((Φ₁.trans Φ₂ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : R⸨X⸩ →ₐ[R] R⸨X⸩) = C₂.ring := by
    rw [← hr₂, ← hr₁, Subalgebra.map_map]
    rfl
  have w016902 : C₁.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 :=
    ((w628867 R g C hg hs hC).1 C.w658876 b C₁ ⟨w055743, hC₁, hg₁, Φ₁, ⟨hΦ₁, hr₁⟩, hf₁⟩).1
  have w989606 : C₂.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 :=
    ((w628867 R g C₁ hg hs hC₁).1 C.w658876 β C₂ ⟨w814361, hC₂, hg₂, Φ₂, ⟨hΦ₂, hr₂⟩, hf₂⟩).1
  obtain ⟨b', hb', w315980⟩ := (w628867 R g C hg hs hC).2 C₂ (Φ₁.trans Φ₂) hC₂ ⟨hΨ, hiso⟩ w989606
  rw [hg₂] at hb'
  refine ⟨b', hb', fun h => ?_⟩
  by_cases hh : h.1 ∈ C.w658876
  · rw [hb'.1 h hh, w055743 h hh, sub_zero]
    exact I.zero_mem
  have key : C₁.v688623 β = Φ₁ (C.v688623 b') := by
    apply Φ₂.injective
    rw [hf₂, ← w315980]
    rfl
  have hdiff : C.v688623 b' - C.v688623 b = ∑ h', β h' • Φ₁.symm (C₁.f h') := by
    apply Φ₁.injective
    rw [map_sub, ← key, map_sum, w569116.v688623, w016902, ← hf₁]
    simp only [w825002, AlgEquiv.apply_symm_apply]
    abel
  have hcoeff := congrArg (fun y : R⸨X⸩ => y.coeff (-(h.1 : ℤ))) hdiff
  simp only [HahnSeries.coeff_sub, w390923 C hC _ h hh, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
    smul_eq_mul] at hcoeff
  rw [hcoeff]
  exact I.sum_mem fun h' _ => I.mul_mem_right _ (hβ h')

private theorem w976866 (w930249 : v754175) (w628867 : w753846) {R' : Type} [CommRing R']
    (C C₁ : w569116 R g) (hg : 0 < g) (hs : IsUnit (small g : R)) (hC : C.v225906) (b : Fin (2 * g) → R)
    (h₁ : C.w864198 C.w658876 b C₁) (w083319 : IsUnit C₁.v511422) (ρ : R →+* R')
    (w572590 : ∀ h < 2 * g, h ∉ C.w658876 → ρ (C₁.v294300 h) = 0) :
    (C.map ρ).w869807 C.w658876 (ρ ∘ b) (C₁.map ρ) := by
  have hl := (w628867 R g C hg hs hC).1 C.w658876 b C₁ h₁
  refine ⟨hl.2.2 R' ρ, ⟨?_, fun h hh w328243 => ?_⟩, ?_⟩
  · change (C₁.f (2 * g)).map ρ = _
    rw [hl.1]
    ext n
    simp [HahnSeries.coeff_single]
  · change (C₁.map ρ).v294300 h = 0
    rw [w965499]
    exact w572590 h hh (h₁.2.2.1 ▸ w328243)
  · rw [((w930249.w814691 R g C₁ h₁.2.1).2.2.2.2.2.1 R' ρ).2.1]
    exact w083319.map ρ

private theorem w921190 {R' : Type} [CommRing R'] (ρ : R →+* R') (a : ℤ) :
    (single a (1 : R)).map ρ = single a (1 : R') := by
  ext n
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem w050687 (w930249 : v754175) (w628867 : w753846) {O : Type} [CommRing O]
    [IsLocalRing O] (C : w569116 O g) (hg : 0 < g) (hs : IsUnit (small g : O)) (hC : C.v225906)
    (b : Fin (2 * g) → O) (hb : ∀ h : Fin (2 * g), h.1 ∈ C.w658876 → b h = 0) (D : w569116 (ResidueField O) g)
    (hD : (C.map (residue O)).w864198 C.w658876 (residue O ∘ b) D) :
    ∃ C₁, C.w864198 C.w658876 b C₁ ∧ C₁.map (residue O) = D := by
  have hsk : IsUnit (small g : ResidueField O) := by simpa using hs.map (residue O)
  have w839977 : (C.map (residue O)).v225906 :=
    ((w930249.w814691 O g C hC).2.2.2.2.2.1 (ResidueField O) (residue O)).1
  have hcell : w147810 g C.w658876 := ⟨hC.card, hC.range⟩
  obtain ⟨Φ, ⟨w140745, w412930⟩, -⟩ := w930249.root O (2 * g) (C.v688623 b) (by omega) (w620428 hg hs)
    (w551201 C hC b)
  obtain ⟨Φ', w312562, w163756⟩ := (((w930249.w700253 O).2 1).2 Φ w140745).2.2.1 (ResidueField O) (residue O)
  rw [map_one] at w312562
  obtain ⟨-, w675665, w105040, Ψ, hΨ, w124298⟩ := hD
  have w197470 : Φ' ((C.map (residue O)).v688623 (residue O ∘ b)) = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [← w178021, w163756, w412930, w921190]
  have w819531 : Φ' = Ψ := by
    obtain ⟨Θ, -, hΘ⟩ := w930249.root (ResidueField O) (2 * g) ((C.map (residue O)).v688623 (residue O ∘ b))
      (by omega) (w620428 hg hsk) (w551201 _ w839977 _)
    rw [hΘ Φ' ⟨w312562, w197470⟩, hΘ Ψ ⟨hΨ.1, w124298⟩]
  have hk : IsUnit ((C.map (residue O)).w635591 Ψ C.w658876) :=
    (w930249.move (ResidueField O) g (C.map (residue O)) 1 Ψ C.w658876 w839977 hΨ.1 hcell).mpr ⟨D, w675665, w105040, hΨ⟩
  rw [← w819531, w302135 C (residue O) Φ Φ' w163756] at hk
  have hunit : IsUnit (C.w635591 Φ C.w658876) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hk.ne_zero
  obtain ⟨C₁, w316317, w905370, w668883⟩ := (w930249.move O g C 1 Φ C.w658876 hC w140745 hcell).mp hunit
  have w598901 : C.w864198 C.w658876 b C₁ := ⟨hb, w316317, w905370, Φ, w668883, w412930⟩
  refine ⟨C₁, w598901, ?_⟩
  have w428092 := ((w628867 O g C hg hs hC).1 C.w658876 b C₁ w598901).2.2 (ResidueField O) (residue O)
  exact ((w628867 (ResidueField O) g (C.map (residue O)) hg hsk w839977).1 C.w658876 (residue O ∘ b) D
    ⟨fun h hh => by simp [hb h hh], w675665, w105040, Ψ, hΨ, w124298⟩).2.1 _ w428092

private theorem w481967 (w930249 : v754175) (w628867 : w753846) (w053241 : v184042) {O : Type}
    [CommRing O] [IsLocalRing O] (C C₁ : w569116 O g) (hg : 0 < g) (hs : IsUnit (small g : O)) (hC : C.v225906)
    (b : Fin (2 * g) → O) (h₁ : C.w864198 C.w658876 b C₁) (w083319 : IsUnit C₁.v511422) (n : ℕ)
    (w572590 : ∀ h < 2 * g, h ∉ C.w658876 → C₁.v294300 h ∈ maximalIdeal O ^ (n + 1)) :
    ∃ b' C₂, C.w864198 C.w658876 b' C₂ ∧ IsUnit C₂.v511422 ∧
      (∀ h < 2 * g, h ∉ C.w658876 → C₂.v294300 h ∈ maximalIdeal O ^ (n + 2)) ∧
      ∀ h, b' h - b h ∈ maximalIdeal O ^ (n + 1) := by
  have w316317 : C₁.v225906 := h₁.2.1
  have w473837 : C₁.w658876 = C.w658876 := h₁.2.2.1
  have hf : C₁.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 := ((w628867 O g C hg hs hC).1 C.w658876 b C₁ h₁).1
  set I := maximalIdeal O ^ (n + 1) with hI
  have w260200 : I ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact Ideal.pow_le_self (by omega)
  let M : Matrix {h : Fin (2 * g) // h.1 ∉ C₁.w658876} {h : Fin (2 * g) // h.1 ∉ C₁.w658876} O :=
    Matrix.of fun h h' => C₁.v137121 C₁.top (single (2 * g + 1 : ℤ) 1 * C₁.f h'.1 *
      LaurentSeries.derivative O (C₁.f (C₁.top + 2 * g - h.1)))
  have hM : IsUnit M.det := w083319
  let e : {h : Fin (2 * g) // h.1 ∉ C₁.w658876} → O := fun h => -((2 * g : ℕ) : O) * C₁.v294300 h.1
  have he : ∀ h, e h ∈ I := fun h => I.mul_mem_left _ (w572590 h.1.1 h.1.2 (w473837 ▸ h.2))
  let β' := Matrix.mulVec M⁻¹ e
  have w887620 : Matrix.mulVec M β' = e := by
    simp only [β', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
  let β : Fin (2 * g) → O := fun h => if hh : h.1 ∉ C₁.w658876 then β' ⟨h, hh⟩ else 0
  have w800312 : ∀ h, β h ∈ I := by
    intro h
    by_cases hh : h.1 ∉ C₁.w658876
    · simp only [β, hh, β', Matrix.mulVec, dotProduct]
      exact I.sum_mem fun j _ => I.mul_mem_left _ (he j)
    · simp only [β, hh, ↓reduceDIte]
      exact I.zero_mem
  have w072074 : ∀ h : Fin (2 * g), h.1 ∈ C₁.w658876 → β h = 0 := by
    intro h hh
    simp [β, hh]
  obtain ⟨C₂, hS, hcong, hnew⟩ := w053241 O g C₁ I β hg hs w316317 hf w260200 w800312 w072074
  have w482092 : C₂.w658876 = C₁.w658876 := hS.2.2.1
  have w831246 : C₂.v225906 := hS.2.1
  obtain ⟨b', hb', hdiff⟩ := w202977 w930249 w628867 C C₁ C₂ hg hs hC b β h₁ (w473837 ▸ hS) I w800312
  refine ⟨b', C₂, hb', ?_, ?_, hdiff⟩
  · have w428092 : C₂.map (residue O) = C₁.map (residue O) := by
      unfold w569116.map
      congr 1
      funext j
      ext w
      simp only [HahnSeries.map_coeff]
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
      have := hcong j (w + j)
      simp only [w569116.c, add_sub_cancel_right] at this
      exact Ideal.pow_le_self (by omega) this
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit,
      ← ((w930249.w814691 O g C₂ w831246).2.2.2.2.2.1 (ResidueField O) (residue O)).2.1, w428092,
      ((w930249.w814691 O g C₁ w316317).2.2.2.2.2.1 (ResidueField O) (residue O)).2.1,
      IsLocalRing.residue_ne_zero_iff_isUnit]
    exact w083319
  · intro h hh w328243
    have w826128 : h ∉ C₁.w658876 := w473837 ▸ w328243
    have key := hnew h hh
    have hsum : ∑ h' : Fin (2 * g), β h' * C₁.v137121 C₁.top (single (2 * g + 1 : ℤ) 1 * C₁.f h'.1 *
        LaurentSeries.derivative O (C₁.f (C₁.top + 2 * g - h))) = e ⟨⟨h, hh⟩, w826128⟩ := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun h' : Fin (2 * g) => h'.1 ∉ C₁.w658876)]
      have h0 : ∑ h' : {h' : Fin (2 * g) // ¬ h'.1 ∉ C₁.w658876}, β h'.1 * C₁.v137121 C₁.top
          (single (2 * g + 1 : ℤ) 1 * C₁.f h'.1.1 * LaurentSeries.derivative O (C₁.f (C₁.top + 2 * g - h))) = 0 :=
        Finset.sum_eq_zero fun h' _ => by rw [w072074 h'.1 (not_not.mp h'.2), zero_mul]
      rw [h0, add_zero, ← w887620]
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
      refine Finset.sum_congr rfl fun h' _ => ?_
      simp only [β, h'.2, not_false_eq_true, ↓reduceDIte, Subtype.coe_eta]
      rw [mul_comm]
    rw [hsum] at key
    have h2 : ((2 * g : ℕ) : O) * C₂.v294300 h ∈ I ^ 2 := by
      have : ((2 * g : ℕ) : O) * C₂.v294300 h =
          ((2 * g : ℕ) : O) * (C₂.v294300 h - C₁.v294300 h) - e ⟨⟨h, hh⟩, w826128⟩ := by
        simp only [e]; ring
      rw [this]; exact key
    obtain ⟨u, hu⟩ := w620428 hg hs
    have h3 : C₂.v294300 h ∈ I ^ 2 := by
      have := (I ^ 2).mul_mem_left (↑u⁻¹ : O) h2
      rwa [← hu, ← mul_assoc, Units.inv_mul, one_mul] at this
    rw [hI, ← pow_mul] at h3
    exact Ideal.pow_le_pow_right (by omega) h3

private theorem v607141 {O : Type} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] {ι : Type}
    (b : ℕ → ι → O) (hb : ∀ n h, b (n + 1) h - b n h ∈ maximalIdeal O ^ (n + 1)) :
    ∃ L : ι → O, ∀ n h, b n h - L h ∈ maximalIdeal O ^ n := by
  have w892588 : ∀ h {m n : ℕ}, m ≤ n → b m h - b n h ∈ maximalIdeal O ^ m := by
    intro h m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have := (maximalIdeal O ^ m).sub_mem ih (Ideal.pow_le_pow_right (by omega) (hb n h))
      convert this using 1
      abel
  have hL : ∀ h, ∃ L : O, ∀ n, b n h - L ∈ maximalIdeal O ^ n := by
    intro h
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := maximalIdeal O) inferInstance (f := fun n => b n h)
      (fun hmn => by rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]; exact w892588 h hmn)
    exact ⟨L, fun n => by have := hL n; rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this⟩
  choose L hL using hL
  exact ⟨L, fun n h => hL h n⟩

private theorem w180799 {σ : Type} (I : Ideal R) (x : σ → R) (p : MvPolynomial σ R) :
    MvPolynomial.eval₂ (Ideal.Quotient.mk I) (Ideal.Quotient.mk I ∘ x) p =
      Ideal.Quotient.mk I (MvPolynomial.eval x p) := by
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, RingHom.comp_id]

private theorem w696930 {σ : Type} (I : Ideal R) (x y : σ → R) (hxy : ∀ i, x i - y i ∈ I)
    (p : MvPolynomial σ R) : MvPolynomial.eval x p - MvPolynomial.eval y p ∈ I := by
  rw [← Ideal.Quotient.eq, ← w180799, ← w180799]
  congr 1
  funext i
  exact Ideal.Quotient.eq.mpr (hxy i)

theorem w733150 : w477471 := by
  intro w930249 w628867 w775948 w053241 normalForm O _ _ _ g C hg hs hC w886878
  set m := maximalIdeal O with hm
  have hsk : IsUnit (small g : ResidueField O) := by simpa using hs.map (residue O)
  have w839977 : (C.map (residue O)).v225906 :=
    ((w930249.w814691 O g C hC).2.2.2.2.2.1 (ResidueField O) (residue O)).1
  obtain ⟨-, ⟨b₀, D, ⟨hD, w547519, w319989⟩, -⟩, -⟩ := normalForm (ResidueField O) g (C.map (residue O)) hg hsk w839977 w886878
  choose lift hlift using IsLocalRing.residue_surjective (R := O)
  let b : Fin (2 * g) → O := fun h => if h.1 ∈ C.w658876 then 0 else lift (b₀ h)
  have hb : ∀ h : Fin (2 * g), h.1 ∈ C.w658876 → b h = 0 := fun h hh => by simp [b, hh]
  have w751357 : residue O ∘ b = b₀ := by
    funext h
    by_cases hh : h.1 ∈ C.w658876
    · simp only [Function.comp_apply, b, hh, ↓reduceIte, map_zero]
      exact (hD.1 h hh).symm
    · simp only [Function.comp_apply, b, hh, ↓reduceIte, hlift]
  rw [← w751357] at hD
  obtain ⟨C₁, hC₁, w073390⟩ := w050687 w930249 w628867 C hg hs hC b hb D hD
  have w431088 : IsUnit C₁.v511422 := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have := ((w930249.w814691 O g C₁ hC₁.2.1).2.2.2.2.2.1 (ResidueField O) (residue O)).2.1
    rw [← this, w073390]
    exact w319989.ne_zero
  have w905207 : ∀ h < 2 * g, h ∉ C.w658876 → C₁.v294300 h ∈ m ^ (0 + 1) := by
    intro h hh w328243
    rw [zero_add, pow_one, hm, ← IsLocalRing.residue_eq_zero_iff, ← w965499, w073390]
    exact w547519.2 h hh (hD.2.2.1 ▸ w328243)
  let w767388 : ℕ → (Fin (2 * g) → O) × w569116 O g → Prop := fun n p =>
    C.w864198 C.w658876 p.1 p.2 ∧ IsUnit p.2.v511422 ∧ ∀ h < 2 * g, h ∉ C.w658876 → p.2.v294300 h ∈ m ^ (n + 1)
  have step : ∀ n p, w767388 n p → ∃ q, w767388 (n + 1) q ∧ ∀ h, q.1 h - p.1 h ∈ m ^ (n + 1) := by
    rintro n ⟨b', C'⟩ ⟨h₁, hj, he⟩
    obtain ⟨b'', C'', h₂, hj₂, he₂, hd⟩ := w481967 w930249 w628867 w053241 C C' hg hs hC b' h₁ hj n he
    exact ⟨(b'', C''), ⟨h₂, hj₂, he₂⟩, hd⟩
  choose next hnext hdiff using step
  let seq : (n : ℕ) → {p // w767388 n p} := fun n =>
    Nat.rec ⟨(b, C₁), hC₁, w431088, w905207⟩ (fun n p => ⟨next n p.1 p.2, hnext n p.1 p.2⟩) n
  have hseq : ∀ n h, (seq (n + 1)).1.1 h - (seq n).1.1 h ∈ m ^ (n + 1) :=
    fun n h => hdiff n (seq n).1 (seq n).2 h
  obtain ⟨L, hL⟩ := v607141 (fun n => (seq n).1.1) hseq
  obtain ⟨P, μ, hrep⟩ := w775948 O g C C.w658876 hg hs hC
  have w245098 : ∀ n, IsUnit (MvPolynomial.eval (seq n).1.1 μ) ∧
      ∀ i, MvPolynomial.eval (seq n).1.1 (P i) ∈ m ^ (n + 1) := by
    intro n
    obtain ⟨hS, hU, hE⟩ := (seq n).2
    have hle : m ^ (n + 1) ≤ m := Ideal.pow_le_self (by omega)
    have w713276 : m ^ (n + 1) ≠ ⊤ := fun htop => (maximalIdeal.isMaximal O).ne_top (top_le_iff.mp (htop ▸ hle))
    have : Nontrivial (O ⧸ m ^ (n + 1)) := Ideal.Quotient.nontrivial_iff.mpr w713276
    have w050337 := w976866 w930249 w628867 C (seq n).1.2 hg hs hC (seq n).1.1 hS hU
      (Ideal.Quotient.mk (m ^ (n + 1))) (fun h hh w328243 => Ideal.Quotient.eq_zero_iff_mem.mpr (hE h hh w328243))
    obtain ⟨hunit, w579418⟩ := (hrep (O ⧸ m ^ (n + 1)) (Ideal.Quotient.mk (m ^ (n + 1)))
      (Ideal.Quotient.mk (m ^ (n + 1)) ∘ (seq n).1.1)).mp ⟨_, w050337⟩
    simp only [w180799] at hunit w579418
    refine ⟨?_, fun i => Ideal.Quotient.eq_zero_iff_mem.mp (w579418 i)⟩
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have := (hunit.map (Ideal.Quotient.factor hle)).ne_zero
    rwa [Ideal.Quotient.factor_mk] at this
  have w748908 : IsUnit (MvPolynomial.eval L μ) := by
    have h1 := w696930 m (seq 1).1.1 L (fun h => by have := hL 1 h; rwa [pow_one] at this) μ
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero] at h1
    rw [← h1, IsLocalRing.residue_ne_zero_iff_isUnit]
    exact (w245098 1).1
  have w686843 : ∀ i, MvPolynomial.eval L (P i) = 0 := by
    intro i
    apply IsHausdorff.haus (I := m) inferInstance
    intro n
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    have h1 := w696930 (m ^ n) ((seq n).1.1) L (hL n) (P i)
    have h2 := Ideal.pow_le_pow_right (I := m) (Nat.le_succ n) ((w245098 n).2 i)
    have h3 := (m ^ n).sub_mem h2 h1
    rwa [sub_sub_cancel] at h3
  obtain ⟨C', hC'⟩ := (hrep O (RingHom.id O) L).mpr ⟨w748908, w686843⟩
  rw [w266864] at hC'
  exact ⟨L, C', hC'⟩

end w439130.w705092.w541206.v476208

import P.M83913

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w439130.w705092.w541206.v476208
open w439130.w705092.w541206

variable {R : Type} [CommRing R]

private def w937822 (J : Ideal R) : Ideal R⸨X⸩ where
  carrier := {y | v804745 (J : Set R) y}
  add_mem' {x y} hx hy n := by
    rw [HahnSeries.coeff_add]
    exact J.add_mem (hx n) (hy n)
  zero_mem' n := by simp
  smul_mem' c y hy n := by
    rw [smul_eq_mul, HahnSeries.coeff_mul]
    exact J.sum_mem fun _ _ => J.mul_mem_left _ (hy _)

private theorem w192986 {J : Ideal R} {y : R⸨X⸩} : y ∈ w937822 J ↔ v804745 (J : Set R) y :=
  Iff.rfl

private theorem w143536 {I J : Ideal R} {x y : R⸨X⸩} (hx : x ∈ w937822 I)
    (hy : y ∈ w937822 J) : x * y ∈ w937822 (I * J) := by
  intro n
  rw [HahnSeries.coeff_mul]
  exact Ideal.sum_mem _ fun _ _ => Ideal.mul_mem_mul (hx _) (hy _)

private theorem w509202 (y : R⸨X⸩) : {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  by_contra hlt
  simp only [Set.mem_Iic, not_le] at hlt
  exact hl (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

private theorem w683625 {ι : Type*} {J : Ideal R} {f : ι → R} (hf : ∀ i, f i ∈ J) :
    ∑ᶠ i, f i ∈ J := by
  classical
  rw [finsum_def]
  split_ifs
  · exact J.sum_mem fun i _ => hf _
  · exact J.zero_mem

variable {g : ℕ}

private theorem w927068 (C : w569116 R g) (i : ℕ) (y : R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))).Finite :=
  (w509202 y).subset fun _ hl => left_ne_zero_of_mul hl

private theorem w427217 (C : w569116 R g) (i : ℕ) (x y : R⸨X⸩) :
    C.v137121 i (x + y) = C.v137121 i x + C.v137121 i y := by
  unfold w569116.v137121
  simp only [HahnSeries.coeff_add, add_mul]
  rw [finsum_add_distrib (w927068 C i x) (w927068 C i y)]
  ring

private theorem w332438 (C : w569116 R g) (i : ℕ) (a : R) (y : R⸨X⸩) :
    C.v137121 i (a • y) = a * C.v137121 i y := by
  unfold w569116.v137121
  simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]
  rw [← mul_finsum' _ _ (w927068 C i y)]
  ring

private theorem w726995 (C : w569116 R g) (i : ℕ) {J : Ideal R} {y : R⸨X⸩} (hy : v804745 (J : Set R) y) :
    C.v137121 i y ∈ J := by
  unfold w569116.v137121
  exact J.sub_mem (hy _) (w683625 fun _ => J.mul_mem_right _ (hy _))

private def w176491 (C : w569116 R g) (i : ℕ) : R⸨X⸩ →+ R :=
  AddMonoidHom.mk' (C.v137121 i) (w427217 C i)

private theorem w620428 (hg : 0 < g) (h : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  have hd : 2 * g ∣ small g :=
    Nat.dvd_factorial (by omega) ((by omega : 2 * g ≤ 4 * g + 2).trans (Nat.le_self_pow (by norm_num) _))
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) h

private theorem w672114 (C : w569116 R g) (hC : C.v225906) {h : ℕ} (hh : h < 2 * g) {n : ℤ}
    (hn : n ≤ -(2 * g : ℕ)) : (C.f h).coeff n = 0 := by
  by_cases w328243 : h ∈ C.w658876
  · rw [hC.zero h w328243]
    simp
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  have hi : i ∉ C.w658876 := fun hi => by
    have := (hC.range i hi).2
    omega
  rw [hC.w730648 h w328243 i hi, ite_eq_right_iff.2 fun e => absurd e (by omega)]

private theorem w551201 (C : w569116 R g) (hC : C.v225906)
    (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1) (b : Fin (2 * g) → R) : w371391 (2 * g) (C.v688623 b) := by
  have hsum : ∀ n ≤ -((2 * g : ℕ) : ℤ), (∑ h, b h • C.f h).coeff n = 0 := fun n hn => by
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun h _ => by
      rw [HahnSeries.coeff_smul, w672114 C hC h.2 hn, smul_zero]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [w569116.v688623, HahnSeries.coeff_add, hsum _ le_rfl, h2g, HahnSeries.coeff_single_same, add_zero]
  · rw [w569116.v688623, HahnSeries.coeff_add, hsum _ hn.le, h2g, HahnSeries.coeff_single_of_ne hn.ne, add_zero]

private theorem w729268 (C : w569116 R g) (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1)
    {I : Ideal R} {b : Fin (2 * g) → R} (hb : ∀ h, b h ∈ I) :
    C.v688623 b - single (-(2 * g : ℕ) : ℤ) 1 ∈ w937822 I := by
  rw [w192986]
  intro n
  rw [w569116.v688623, h2g, add_sub_cancel_left, HahnSeries.coeff_sum]
  exact I.sum_mem fun h _ => by
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    exact I.mul_mem_right _ (hb h)

private theorem w054361 (hS : v754175) (C : w569116 R g) (hg : 0 < g)
    (w740289 : IsUnit (small g : R)) (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1) {I : Ideal R}
    {b : Fin (2 * g) → R} (hb : ∀ h, b h ∈ I) {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : w575226 1 Φ)
    (w181837 : Φ (C.v688623 b) = single (-(2 * g : ℕ) : ℤ) 1) (y : R⸨X⸩) : Φ y - y ∈ w937822 I := by
  classical
  set ρ := Ideal.Quotient.mk I
  obtain ⟨Φ', w763155, w163756⟩ := (((hS.w700253 R).2 1).2 Φ hΦ).2.2.1 (R ⧸ I) ρ
  rw [map_one] at w763155
  have w240005 : (single (-(2 * g : ℕ) : ℤ) (1 : R)).map ρ = single (-(2 * g : ℕ) : ℤ) 1 := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
    split_ifs <;> simp
  have hy0 : (C.v688623 b).map ρ = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [← w240005]
    ext n
    simp only [HahnSeries.map_coeff]
    exact Ideal.Quotient.eq.2 (by simpa [HahnSeries.coeff_sub] using w729268 C h2g hb n)
  have hmonic : w371391 (2 * g) ((C.v688623 b).map ρ) := by
    rw [hy0]
    refine ⟨HahnSeries.coeff_single_same _ _, fun n hn => HahnSeries.coeff_single_of_ne hn.ne⟩
  have hunit : IsUnit ((2 * g : ℕ) : R ⧸ I) := by
    have := (w620428 hg w740289).map ρ
    rwa [map_natCast] at this
  have hrefl : Φ' = AlgEquiv.refl :=
    (hS.root (R ⧸ I) (2 * g) ((C.v688623 b).map ρ) (by omega) hunit hmonic).unique
      ⟨w763155, by rw [w163756, w181837, w240005]⟩ ⟨(hS.w700253 (R ⧸ I)).1, hy0⟩
  have w428092 : (Φ y).map ρ = y.map ρ := by rw [← w163756, hrefl]; rfl
  intro n
  have := congrArg (fun z : (R ⧸ I)⸨X⸩ => z.coeff n) w428092
  simp only [HahnSeries.map_coeff] at this
  simpa [HahnSeries.coeff_sub] using Ideal.Quotient.eq.1 this

private theorem w245789 (C : w569116 R g) (hC : C.v225906) {I : Ideal R} (hI : I ≤ Ideal.jacobson ⊥)
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : ∀ y, Φ y - y ∈ w937822 I) : IsUnit (C.w635591 Φ C.w658876) := by
  classical
  set ρ := Ideal.Quotient.mk I
  have hinf : {n : ℕ | n ∉ C.w658876}.Infinite := C.w658876.finite_toSet.infinite_compl
  have w557112 : ρ (C.w635591 Φ C.w658876) = ρ 1 := by
    unfold w569116.w635591
    rw [RingHom.map_det, map_one, ← Matrix.det_one (n := Fin g) (R := R ⧸ I)]
    congr 1
    ext a a'
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
    have hm0 := hΦ (C.f (Nat.nth (· ∉ C.w658876) a)) (-(Nat.nth (· ∉ C.w658876) a' : ℤ))
    rw [HahnSeries.coeff_sub] at hm0
    have hm := Ideal.Quotient.eq.2 hm0
    rw [hm, hC.w730648 _ (Nat.nth_mem_of_infinite hinf a) _ (Nat.nth_mem_of_infinite hinf a')]
    by_cases h : a = a'
    · subst h
      simp
    · have w713276 : Nat.nth (· ∉ C.w658876) a' ≠ Nat.nth (· ∉ C.w658876) a :=
        fun e => h (Fin.ext (Nat.nth_injective hinf e).symm)
      simp [w713276, h]
  have hmem : C.w635591 Φ C.w658876 - 1 ∈ Ideal.jacobson ⊥ := hI (Ideal.Quotient.eq.1 w557112)
  simpa using Ideal.mem_jacobson_bot.1 hmem 1

private theorem w340584 (hS : v754175) (C C' : w569116 R g) (hC : C.v225906) (hC' : C'.v225906)
    (w473837 : C'.w658876 = C.w658876) {I : Ideal R} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.v463352 C' 1 Φ)
    (hΦ : ∀ y, Φ y - y ∈ w937822 I) (j : ℕ) (w : ℤ) : C'.c j w - C.c j w ∈ I := by
  classical
  set ρ := Ideal.Quotient.mk I
  have w428092 : ∀ y : R⸨X⸩, (Φ y).map ρ = y.map ρ := fun y => by
    ext n
    simp only [HahnSeries.map_coeff]
    exact Ideal.Quotient.eq.2 (by simpa [HahnSeries.coeff_sub] using hΦ y n)
  obtain ⟨hvalid, -, -, -, w411043⟩ := (hS.w814691 R g C hC).2.2.2.2.2.1 (R ⧸ I) ρ
  have hvalid' := ((hS.w814691 R g C' hC').2.2.2.2.2.1 (R ⧸ I) ρ).1
  have w118699 : w575226 (Units.map (ρ : R →* R ⧸ I) 1) AlgEquiv.refl := by
    rw [map_one]
    exact (hS.w700253 (R ⧸ I)).1
  have w633072 := (w411043 C' 1 Φ AlgEquiv.refl hC' hiso w118699 fun y => (w428092 y).symm).2
  have w467729 : (C'.map ρ).ring = (C.map ρ).ring := by
    rw [← w633072]
    ext z
    simp
  have heq := (hS.w814691 (R ⧸ I) g (C.map ρ) hvalid).2.2.1 (C'.map ρ) hvalid'
    (by simp only [w569116.map, w473837]) w467729
  have := congrArg (fun D : w569116 (R ⧸ I) g => (D.f j).coeff (w - j)) heq
  simp only [w569116.map, HahnSeries.map_coeff] at this
  exact Ideal.Quotient.eq.1 this

private theorem w981934 (hS : v754175) (C : w569116 R g) (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1)
    {I : Ideal R} {b : Fin (2 * g) → R} (hb : ∀ h, b h ∈ I) {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : w575226 1 Φ)
    (w262299 : ∀ y, Φ y - y ∈ w937822 I) (w181837 : Φ (C.v688623 b) = single (-(2 * g : ℕ) : ℤ) 1) :
    (2 * g : ℕ) • (Φ (single 1 1) - single 1 1) - single (2 * g + 1 : ℤ) 1 * ∑ h, b h • C.f h ∈
      w937822 (I ^ 2) := by
  set ε := Φ (single 1 1) - single 1 1
  set B := ∑ h, b h • C.f h
  set w396367 := LaurentSeries.derivative R (single (-(2 * g : ℕ) : ℤ) (1 : R))
  have hy0 : C.v688623 b = single (-(2 * g : ℕ) : ℤ) 1 + B := by rw [w569116.v688623, h2g]
  have w512847 := ((((hS.w700253 R).2 1).2 Φ hΦ).2.2.2 I (w262299 (single 1 1)) (C.v688623 b)).2
  rw [w181837, hy0, map_add] at w512847
  have hB : B ∈ w937822 I := (w937822 I).sum_mem fun h _ n => by
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    exact I.mul_mem_right _ (hb h)
  have hB' : LaurentSeries.derivative R B ∈ w937822 I := fun n => by
    rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
    exact zsmul_mem (hB _) _
  have w841213 : ε * LaurentSeries.derivative R B ∈ w937822 (I ^ 2) := by
    rw [sq]
    exact w143536 (w262299 _) hB'
  have w361782 : single (2 * g + 1 : ℤ) 1 * w396367 = -((2 * g : ℕ) : R⸨X⸩) := by
    rw [← HahnSeries.single_zero_natCast, ← HahnSeries.single_neg]
    simp only [w396367, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single,
      HahnSeries.single_mul_single, Ring.choose_one_right, one_mul]
    congr 1
    · congr 1
      push_cast
      ring
    · simp
  have key : (2 * g : ℕ) • ε - single (2 * g + 1 : ℤ) 1 * B =
      single (2 * g + 1 : ℤ) 1 * (single (-(2 * g : ℕ) : ℤ) 1 - (single (-(2 * g : ℕ) : ℤ) 1 + B) -
        ε * (w396367 + LaurentSeries.derivative R B)) + single (2 * g + 1 : ℤ) 1 * (ε * LaurentSeries.derivative R B) := by
    rw [nsmul_eq_mul]
    linear_combination ε * w361782
  rw [key]
  exact (w937822 (I ^ 2)).add_mem ((w937822 (I ^ 2)).mul_mem_left _ w512847)
    ((w937822 (I ^ 2)).mul_mem_left _ w841213)

private theorem w821359 (hS : v754175) (C C' : w569116 R g) (hC : C.v225906) (hC' : C'.v225906)
    (w473837 : C'.w658876 = C.w658876) {I : Ideal R} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.v463352 C' 1 Φ)
    (hΦ : ∀ y, Φ y - y ∈ w937822 I) (k : ℕ) :
    (C'.f k).coeff (-(C.top : ℤ)) - (C.f k).coeff (-(C.top : ℤ)) - C.v137121 C.top (Φ (C.f k) - C.f k) ∈
      I ^ 2 := by
  set t := C.top
  set y := Φ (C.f k)
  have hfin : ∀ (x : R⸨X⸩) (e : ℕ → R), (Function.support fun l : ℕ => x.coeff (-(l : ℤ)) * e l).Finite :=
    fun x e => (w509202 x).subset fun l hl => left_ne_zero_of_mul hl
  have hy : y ∈ C'.ring := by
    rw [← hiso.2]
    exact Subalgebra.mem_map.2 ⟨C.f k, Algebra.subset_adjoin ⟨k, rfl⟩, rfl⟩
  have w354342 := ((hS.w814691 R g C' hC').1 y).1 hy
  have w639332 : y.coeff (-(t : ℤ)) = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) := by
    have hs : (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) • C'.f l).Finite :=
      (w509202 y).subset fun l hl h0 => hl (by simp only [h0, zero_smul])
    have := (HahnSeries.coeff.addMonoidHom (R := R) (-(t : ℤ))).map_finsum hs
    simp only [HahnSeries.coeff.addMonoidHom_apply, HahnSeries.coeff_smul, smul_eq_mul] at this
    rw [← this, ← w354342]
  have hA : ∑ᶠ l : ℕ, (C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) = (C'.f k).coeff (-(t : ℤ)) := by
    rw [finsum_eq_single _ k]
    · by_cases hk : k ∈ C.w658876
      · simp [hC.zero k hk, hC'.zero k (w473837 ▸ hk)]
      · simp [hC.w730648 k hk k hk]
    · intro l hl
      by_cases hlg : l ∈ C.w658876
      · simp [hC'.zero l (w473837 ▸ hlg)]
      by_cases hk : k ∈ C.w658876
      · simp [hC.zero k hk]
      · simp [hC.w730648 k hk l hlg, hl]
  have hdiff : ∀ l : ℕ, (C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ)) ∈ I := fun l => by
    have := w340584 hS C C' hC hC' w473837 hiso hΦ l ((l : ℤ) - t)
    simpa only [w569116.c, sub_sub_cancel_left] using this
  have h1 : ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) =
      ∑ᶠ l : ℕ, (C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) +
        ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) := by
    rw [← finsum_add_distrib (hfin _ _) (hfin _ _)]
    exact finsum_congr fun l => by rw [HahnSeries.coeff_sub]; ring
  have h2 : ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * ((C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ))) =
      ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) -
        ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * (C.f l).coeff (-(t : ℤ)) := by
    rw [← finsum_sub_distrib (hfin _ _) (hfin _ _)]
    exact finsum_congr fun l => by ring
  have hmem : ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) *
      ((C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ))) ∈ I ^ 2 :=
    w683625 fun l => by
      rw [sq]
      exact Ideal.mul_mem_mul (hΦ (C.f k) _) (hdiff l)
  have hE : (C'.f k).coeff (-(t : ℤ)) - (C.f k).coeff (-(t : ℤ)) - C.v137121 t (y - C.f k) =
      -∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * ((C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ))) := by
    unfold w569116.v137121
    rw [HahnSeries.coeff_sub]
    linear_combination (-1 : R) * w639332 - h1 - hA + h2
  rw [hE]
  exact (I ^ 2).neg_mem hmem

theorem w226562 : w603379 := by
  intro hS R _ g C I b hg w740289 hC h2g hI w577920 w776035
  obtain ⟨Φ, ⟨hΦ, w181837⟩, -⟩ :=
    hS.root R (2 * g) (C.v688623 b) (by omega) (w620428 hg w740289) (w551201 C hC h2g b)
  have w262299 := w054361 hS C hg w740289 h2g w577920 hΦ w181837
  obtain ⟨C', hC', w473837, hiso⟩ :=
    (hS.move R g C 1 Φ C.w658876 hC hΦ ⟨hC.card, hC.range⟩).1 (w245789 C hC hI w262299)
  refine ⟨C', ⟨w776035, hC', w473837, Φ, hiso, w181837⟩, w340584 hS C C' hC hC' w473837 hiso w262299, ?_⟩
  intro h _
  have htop : C'.top = C.top := by simp only [w569116.top, w473837]
  set k := C.top + 2 * g - h
  set P := w176491 C C.top
  set ε := Φ (single 1 1) - single 1 1
  set d := LaurentSeries.derivative R (C.f k)
  have h1 := w821359 hS C C' hC hC' w473837 hiso w262299 k
  have h2 := w981934 hS C h2g w577920 hΦ w262299 w181837
  have h3 : P (Φ (C.f k) - C.f k - ε * d) ∈ I ^ 2 :=
    w726995 C C.top ((((hS.w700253 R).2 1).2 Φ hΦ).2.2.2 I (w262299 (single 1 1)) (C.f k)).2
  have h4 : P (((2 * g : ℕ) • ε - single (2 * g + 1 : ℤ) 1 * ∑ h', b h' • C.f h') * d) ∈ I ^ 2 :=
    w726995 C C.top ((w937822 (I ^ 2)).mul_mem_right d h2)
  have h5 : P (single (2 * g + 1 : ℤ) 1 * (∑ h', b h' • C.f h') * d) =
      ∑ h', b h' * C.v137121 C.top (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d) := by
    rw [Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [show single (2 * g + 1 : ℤ) 1 * (b h' • C.f h'.1) * d =
        b h' • (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d) by
      rw [w075639, w075639]; ring]
    exact w332438 C C.top _ _
  rw [sub_mul, map_sub, smul_mul_assoc, map_nsmul, h5] at h4
  rw [map_sub] at h3
  have hP : ∀ y, P y = C.v137121 C.top y := fun _ => rfl
  simp only [hP] at h1 h3 h4
  unfold w569116.v294300
  rw [htop]
  have key : ((2 * g : ℕ) : R) * ((C'.f k).coeff (-(C.top : ℤ)) - (C.f k).coeff (-(C.top : ℤ))) -
      ∑ h', b h' * C.v137121 C.top (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d) =
      ((2 * g : ℕ) : R) * ((C'.f k).coeff (-(C.top : ℤ)) - (C.f k).coeff (-(C.top : ℤ)) -
        C.v137121 C.top (Φ (C.f k) - C.f k)) +
      ((2 * g : ℕ) : R) * (C.v137121 C.top (Φ (C.f k) - C.f k) - C.v137121 C.top (ε * d)) +
      ((2 * g : ℕ) • C.v137121 C.top (ε * d) -
        ∑ h', b h' * C.v137121 C.top (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d)) := by
    rw [nsmul_eq_mul]
    ring
  rw [key]
  exact (I ^ 2).add_mem ((I ^ 2).add_mem ((I ^ 2).mul_mem_left _ h1) ((I ^ 2).mul_mem_left _ h3)) h4

end w439130.w705092.w541206.v476208

import Mathlib
import P.M33870
import P.M96595
import P.M51015
import P.M75715
import P.M78813
import P.M34496
import P.M52242
import P.M50327
import P.M54518
import P.M43736

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma w457321 {L' : Type} [Field L'] [NumberField L'] {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (a b : ℕ) : ζ ^ a = ζ ^ b ↔ ((a : ZMod Q) = b) := by
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨Q, hQ, hζ.pow_eq_one⟩
  rw [ZMod.natCast_eq_natCast_iff, hζ.eq_orderOf]
  exact hfin.pow_eq_pow_iff_modEq

private lemma w718001 {R : Type} [CommRing R] (P A : Ideal R) (hP : P.IsMaximal)
    (h : ¬ A ≤ P) : IsCoprime P A := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra w713276
  exact h (le_sup_right.trans (hP.eq_of_le w713276 le_sup_left).ge)

private lemma w745589 {R : Type} [CommRing R] [IsDomain R] (I J : Ideal R) (hI : I ≠ ⊥)
    (w513829 : J ≠ ⊥) : I * J ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot] at hI w513829 ⊢
  exact mul_ne_zero hI w513829

private lemma w796160 {R : Type} [CommRing R] [IsDomain R] (I : Ideal R) (n : ℕ)
    (hI : I ≠ ⊥) : I ^ n ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot] at hI ⊢
  exact pow_ne_zero n hI

theorem w262430 (hH : w632576) (h₁ : w603684) (h₂ : w854414)
    {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra K L] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois K L'] (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) {Q : ℕ}
    (hQ : Q.Prime) (w376242 : 2 < Q) {ζ : 𝓞 L'} (hζ : IsPrimitiveRoot ζ Q)
    (w363334 : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
      g = 1)
    (hunr : ∀ p : Ideal (𝓞 K), p.IsMaximal → (Q : 𝓞 K) ∉ p → ¬ w988379 K L p →
      ¬ w988379 K L' p)
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (w919261 : ∀ p : Ideal (𝓞 K), p.IsMaximal → w988379 K L p → m ≤ p)
    {x y : Ideal (𝓞 K)} (hx : x.IsMaximal) (hy : y.IsMaximal) (hxm : IsCoprime x m)
    (w895458 : IsCoprime y m) (hxQ : (Q : 𝓞 K) ∉ x) (w879846 : (Q : 𝓞 K) ∉ y) (c : ℕ)
    (hσ : v254319 K L x = v254319 K L y ^ c)
    (ht : ((Ideal.absNorm x : ℕ) : ZMod Q) = ((Ideal.absNorm y : ℕ) : ZMod Q) ^ c)
    (w472461 : orderOf (v254319 K L y) ∣ orderOf ((Ideal.absNorm y : ℕ) : ZMod Q)) :
    w139705 K L m x (y ^ c) := by
  classical
  have hab : ∀ a b : Gal(L/K), a * b = b * a := fun a b => hψ (by rw [map_mul, map_mul, mul_comm])
  have w307765 : 0 < Q := hQ.pos
  have : NeZero Q := ⟨hQ.ne_zero⟩
  have w314017 : ∀ g : Gal(L'/K), ∃ a : ℕ, g • ζ = ζ ^ a := by
    intro g
    have h1 : (g • ζ) ^ Q = 1 := by rw [← smul_pow', hζ.pow_eq_one, smul_one]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
    exact ⟨i, hi.symm⟩
  have hab' : ∀ a b : Gal(L'/K), a * b = b * a := by
    intro a b
    obtain ⟨i, hi⟩ := w314017 a
    obtain ⟨j, hj⟩ := w314017 b
    refine w811543 hζ w363334 ?_ ?_
    · change AlgEquiv.restrictNormalHom L (a * b) = AlgEquiv.restrictNormalHom L (b * a)
      rw [map_mul, map_mul, hab]
    · rw [mul_smul, mul_smul, hi, hj, smul_pow', smul_pow', hi, hj, ← pow_mul, ← pow_mul, mul_comm]
  have hnr : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsCoprime p m → ¬ w988379 K L p := by
    intro p hp w527694 hr
    have hle := w919261 p hp hr
    rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hle] at w527694
    exact hp.ne_top w527694
  have hxL := hnr x hx hxm
  have hyL := hnr y hy w895458
  have w924119 := hunr x hx hxQ hxL
  have w673840 := hunr y hy w879846 hyL
  obtain ⟨hxr, hxz⟩ := w675391 hζ w363334 hab hab' hx hxQ hxL w924119
  obtain ⟨hyr, hyz⟩ := w675391 hζ w363334 hab hab' hy w879846 hyL w673840
  have w908602 : ∀ k : ℕ, v254319 K L' y ^ k • ζ = ζ ^ (Ideal.absNorm y) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, hyz, smul_pow', ih, ← pow_mul, ← pow_succ]
  have hres : ∀ k : ℕ, (v254319 K L' y ^ k).restrictNormal L = v254319 K L y ^ k := by
    intro k
    change AlgEquiv.restrictNormalHom L (v254319 K L' y ^ k) = _
    rw [map_pow]
    exact congrArg (· ^ k) hyr
  have hxy : v254319 K L' x = v254319 K L' y ^ c := by
    refine w811543 hζ w363334 ?_ ?_
    · rw [hxr, hres, hσ]
    · rw [hxz, w908602, w457321 hζ w307765, ht, Nat.cast_pow]
  set H : Subgroup Gal(L'/K) := Subgroup.zpowers (v254319 K L' y) with w736681
  set E := IntermediateField.fixedField H with w730890
  have hfix : IntermediateField.fixingSubgroup E = H := IntermediateField.fixingSubgroup_fixedField H
  have w615448 : ∀ g : Gal(L'/E), g.restrictScalars K ∈ H := by
    intro g
    rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    exact g.commutes ⟨z, hz⟩
  have w906795 : ∀ (g : Gal(L'/E)) (n : ℕ), (g ^ n).restrictScalars K = (g.restrictScalars K) ^ n :=
    fun g n => map_pow (AlgEquiv.restrictScalarsHom K : Gal(L'/E) →* Gal(L'/K)) g n
  have w067809 : ∀ g : Gal(L'/E), g • ζ = (g.restrictScalars K) • ζ := fun g => rfl
  have w223831 : v254319 K L' x ∈ H := by rw [hxy]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) c
  have w350479 : v254319 K L' y ∈ H := Subgroup.mem_zpowers _
  obtain ⟨w028937, hPx, w120918⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L') x
  obtain ⟨w309431, w595624, w236037⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L') y
  have w729473 : w028937.under (𝓞 K) = x := ((Ideal.liesOver_iff _ _).mp w120918).symm
  have w541616 : w309431.under (𝓞 K) = y := ((Ideal.liesOver_iff _ _).mp w236037).symm
  obtain ⟨w876650, w978978, w636690⟩ := w170872 hab' H hx w924119 w223831 w028937 w729473
  obtain ⟨w515559, w939600, w179044⟩ := w170872 hab' H hy w673840 w350479 w309431 w541616
  have w319534 : ∀ g : Gal(L'/E), ∃ n : ℕ, g = v254319 E L' (w309431.under (𝓞 E)) ^ n := by
    intro g
    obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers).mpr (w615448 g)
    refine ⟨n, AlgEquiv.restrictScalars_injective K ?_⟩
    rw [w906795, w179044]
    exact hn.symm
  have w695356 : ∀ g : Gal(L'/E), g • ζ = ζ → g = 1 := by
    intro g hg
    obtain ⟨n, rfl⟩ := w319534 g
    rw [w067809, w906795, w179044] at hg
    have h2 : ζ ^ (Ideal.absNorm y) ^ n = ζ ^ 1 := by rw [pow_one, ← w908602]; exact hg
    have h3 := (w457321 hζ w307765 _ _).mp h2
    rw [Nat.cast_pow, Nat.cast_one] at h3
    have h5 : v254319 K L y ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp (w472461.trans (orderOf_dvd_of_pow_eq_one h3))
    have w911673 : v254319 K L' y ^ n = 1 := by
      refine w811543 hζ w363334 ?_ ?_
      · rw [hres, h5]
        change (1 : Gal(L/K)) = AlgEquiv.restrictNormalHom L 1
        rw [map_one]
      · rw [hg, one_smul]
    refine AlgEquiv.restrictScalars_injective K ?_
    rw [w906795, w179044, w911673]
    rfl
  have : IsCyclic Gal(L'/E) := ⟨⟨v254319 E L' (w309431.under (𝓞 E)), fun g => by
    obtain ⟨n, rfl⟩ := w319534 g
    exact ⟨n, by simp⟩⟩⟩
  obtain ⟨w430347, w041076⟩ := w489812 (G := Gal(L'/E))
  obtain ⟨m₀, hm₀, w238926, w441061⟩ :=
    w379231 hH h₁ h₂ w430347 w041076 hQ w376242 hζ w695356
  set X := w028937.under (𝓞 E) with w836095
  set Y := w309431.under (𝓞 E) with w850221
  have w334160 : X.IsMaximal := Ideal.IsMaximal.under _ _
  have w819703 : Y.IsMaximal := Ideal.IsMaximal.under _ _
  have hx0 : x ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hx (NumberField.RingOfIntegers.not_isField K)
  have hy0 : y ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hy (NumberField.RingOfIntegers.not_isField K)
  have w966046 : X ≠ ⊥ := fun h => hx0 (by rw [← w876650, h, Ideal.relNorm_bot])
  have w597482 : Y ≠ ⊥ := fun h => hy0 (by rw [← w515559, h, Ideal.relNorm_bot])
  have w815779 : X.under (𝓞 K) = x := by rw [w836095, Ideal.under_under]; exact w729473
  have w388665 : Y.under (𝓞 K) = y := by rw [w850221, Ideal.under_under]; exact w541616
  set w597002 : Ideal (𝓞 E) := m₀ * Ideal.span {(Q : 𝓞 E)} * m.map (algebraMap (𝓞 K) (𝓞 E)) with w447258
  have w015511 : (Q : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne_zero
  have w672888 : w597002 ≠ ⊥ := w745589 _ _ (w745589 _ _ hm₀ (by rwa [Ne, Ideal.span_singleton_eq_bot]))
    (Ideal.map_ne_bot_of_ne_bot hm)
  have w838759 : w597002 ≤ m₀ := Ideal.mul_le_left.trans Ideal.mul_le_left
  have w892970 : w597002 ≤ Ideal.span {(Q : 𝓞 E)} := Ideal.mul_le_left.trans Ideal.mul_le_right
  have w019485 : w597002 ≤ m.map (algebraMap (𝓞 K) (𝓞 E)) := Ideal.mul_le_right
  have w298730 : ∀ (P : Ideal (𝓞 E)) (p : Ideal (𝓞 K)), P.IsMaximal → p.IsMaximal →
      P.under (𝓞 K) = p → (Q : 𝓞 K) ∉ p → IsCoprime p m → ¬ w988379 E L' P →
      IsCoprime P w597002 := by
    intro P p hP hp hPp hpQ w527694 w895930
    refine IsCoprime.mul_right (IsCoprime.mul_right ?_ ?_) ?_
    · exact w718001 P _ hP (fun h => w895930 ((w238926 P hP).mp h))
    · refine w718001 P _ hP (fun h => hpQ ?_)
      rw [← hPp]
      show algebraMap (𝓞 K) (𝓞 E) (Q : 𝓞 K) ∈ P
      rw [map_natCast]
      exact h (Ideal.mem_span_singleton_self _)
    · refine w718001 P _ hP (fun h => ?_)
      have hle : m ≤ p := by rw [← hPp]; exact Ideal.map_le_iff_le_comap.mp h
      rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hle] at w527694
      exact hp.ne_top w527694
  have w327966 : IsCoprime X w597002 := w298730 X x w334160 hx w815779 hxQ hxm w978978
  have w776505 : IsCoprime Y w597002 := w298730 Y y w819703 hy w388665 w879846 w895458 w939600
  have w171827 : v254319 E L' X = v254319 E L' Y ^ c :=
    AlgEquiv.restrictScalars_injective K (by rw [w636690, w906795, w179044, hxy])
  have w515247 : v254319 E L' Y ^ orderOf (v254319 K L' y) = 1 :=
    AlgEquiv.restrictScalars_injective K (by rw [w906795, w179044, pow_orderOf_eq_one]; rfl)
  have w577737 : ∀ n : ℕ, w484103 E L' w430347 (Y ^ n) = ((w430347 (v254319 E L' Y ^ n) : ℂˣ) : ℂ) := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, map_one, Units.val_one, Ideal.one_eq_top, w985646]
    | succ n ih =>
      rw [pow_succ, w782079 w430347 (w796160 _ _ w597482) w597482, ih,
        w737408 w430347 w819703 w597482, pow_succ, map_mul, Units.val_mul]
  have hr : 0 < orderOf (v254319 K L' y) := orderOf_pos _
  have w652731 : c + c * (orderOf (v254319 K L' y) - 1) = orderOf (v254319 K L' y) * c := by
    obtain ⟨s, hs⟩ : ∃ s, orderOf (v254319 K L' y) = s + 1 := ⟨orderOf (v254319 K L' y) - 1, by omega⟩
    rw [hs, Nat.add_sub_cancel]
    ring
  have w036682 : ∀ I : Ideal (𝓞 E), I ≠ ⊥ → IsCoprime I w597002 →
      w484103 E L' w430347 I = ((w430347 (v254319 E L' Y ^ c) : ℂˣ) : ℂ) →
      w139705 E L' w597002 (I * Y ^ (c * (orderOf (v254319 K L' y) - 1))) ⊤ := by
    intro I hI hIc w954355
    refine (w441061 w597002 w672888 w838759 w892970 _ (w745589 _ _ hI (w796160 _ _ w597482))
      (IsCoprime.mul_left hIc (IsCoprime.pow_left w776505))).mp ?_
    rw [w782079 w430347 hI (w796160 _ _ w597482), w954355, w577737, ← Units.val_mul, ← map_mul,
      ← pow_add, w652731, pow_mul, w515247, one_pow, map_one, Units.val_one]
  have hN1 := w036682 X w966046 w327966 (by rw [w737408 w430347 w334160 w966046, w171827])
  have hN2 := w036682 (Y ^ c) (w796160 _ _ w597482) (IsCoprime.pow_left w776505) (w577737 c)
  have hXY : w139705 E L' w597002 X (Y ^ c) :=
    v043024.w530772 (w796160 _ _ w597482)
      (v043024.w200502 hN1 (v043024.w347216 hN2))
  have hfin := w412990 (K := K) (E := E) (L := L) (L' := L')
    (w235358 w376242 hζ) m w019485 hXY
  rwa [map_pow, w876650, w515559] at hfin

end

end w507089

end v648205

module
public import P.M24849
public import P.M85353
public import P.M19590
public import P.M63980
public import P.M67509
public import P.M92152

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w439130.w056416 w439130.v587466 TensorProduct

variable {g M : ℕ}

theorem w250409 {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A] {a : A} (ha : a ≠ 0) :
    Algebra.trdeg ℚ (Localization.Away a) = Algebra.trdeg ℚ A := by
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors ha
  have := (faithfulSMul_iff_algebraMap_injective A (Localization.Away a)).2 (IsLocalization.injective _ hle)
  have : FaithfulSMul ℚ A := (faithfulSMul_iff_algebraMap_injective ℚ A).2 (algebraMap ℚ A).injective
  have := IsLocalization.isAlgebraic (Localization.Away a) (Submonoid.powers a)
  have : IsDomain (Localization.Away a) := IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away a) hle
  have h0 : Algebra.trdeg A (Localization.Away a) = 0 := trdeg_eq_zero
  rw [← trdeg_add_eq ℚ A (A := Localization.Away a), h0, add_zero]

theorem w283407 {M : ℕ} (f : Frame g M) {i j : w594081 g} (hij : i ≠ j) :
    w637918 (Function.update (fun s => w252331 M (f s)) i (w252331 M (f j))) = 0 := by
  rw [w637918, w999892.v882934, Matrix.det_zero_of_row_eq hij]
  · simp
  · funext t
    simp only [Matrix.of_apply, Function.update_self, Function.update_of_ne hij.symm]

theorem w328954 {B : Type} [CommRing B] [Algebra B (w660187 g)]
    {h : w034115 g} (hh : h ∈ w666587 g M)
    (hB : ∀ x : w660187 g, x ∈ (algebraMap B (w660187 g)).range ↔
      ∃ (m : ℕ) (F : w034115 g), F ∈ w666587 g M ∧ x * w837711 g h ^ m = w837711 g F)
    (f : Frame g M) (i : w594081 g) (E : Derivation ℂ (w660187 g) (w660187 g))
    (hE : ∀ F : w034115 g, E (w837711 g F) =
      w837711 g (w637918 (Function.update (fun s => w252331 M (f s)) i F)))
    {x : w660187 g} (hx : x ∈ (algebraMap B (w660187 g)).range) :
    E x ∈ (algebraMap B (w660187 g)).range := by
  obtain ⟨m, F, hF, hxF⟩ := (hB x).1 hx
  set J : w034115 g → w034115 g := fun G => w637918 (Function.update (fun s => w252331 M (f s)) i G)
  have h1 := congrArg E hxF
  rw [Derivation.leibniz, Derivation.leibniz_pow, hE, hE, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul] at h1
  refine (hB _).2 ⟨m + m, J F * h ^ m - (m : w034115 g) * F * h ^ (m - 1) * J h, ?_, ?_⟩
  · exact sub_mem (mul_mem (w233715 hF f i) (pow_mem hh m))
      (mul_mem (mul_mem (mul_mem (Subalgebra.natCast_mem _ m) hF) (pow_mem hh _))
        (w233715 hh f i))
  · rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast, ← hxF]
    linear_combination w837711 g h ^ m * h1

theorem w269467 {B : Type} [CommRing B] [Algebra B (w660187 g)] [Algebra ℚ B]
    (hinj : Function.Injective (algebraMap B (w660187 g))) {h : w034115 g} (hh : h ∈ w666587 g M)
    (hh₀ : h ≠ 0) (hB : ∀ b : B, ∃ (m : ℕ) (F : w034115 g), F ∈ w666587 g M ∧
      algebraMap B (w660187 g) b * w837711 g h ^ m = w837711 g F) :
    Algebra.trdeg ℚ B ≤ Algebra.trdeg ℚ (w666587 g M) := by
  let h' : w666587 g M := ⟨h, hh⟩
  have hh' : h' ≠ 0 := fun e => hh₀ (congrArg Subtype.val e)
  let φ : w666587 g M →+* w660187 g := (w837711 g).toRingHom.comp (w666587 g M).val.toRingHom
  have hφ : Function.Injective φ := w116852.comp Subtype.val_injective
  have w362033 : φ h' ≠ 0 := (map_ne_zero_iff φ hφ).2 hh'
  have hunit : ∀ s : Submonoid.powers h', IsUnit (φ s) := by
    rintro ⟨_, n, rfl⟩
    exact (map_pow φ h' n).symm ▸ (w362033.isUnit.pow n)
  let L := Localization.Away h'
  let ψ : L →+* w660187 g := IsLocalization.lift (M := Submonoid.powers h') hunit
  have hle : Submonoid.powers h' ≤ nonZeroDivisors (w666587 g M) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hh'
  have hL : Function.Injective (algebraMap (w666587 g M) L) := IsLocalization.injective L hle
  have hψ : Function.Injective ψ := (IsLocalization.lift_injective_iff hunit).2 fun x y =>
    ⟨fun e => congrArg φ (hL e), fun e => congrArg _ (hφ e)⟩
  let w023991 : L →ₐ[ℚ] w660187 g := ψ.toRatAlgHom
  have hmem : ∀ b : B, (algebraMap B (w660187 g)).toRatAlgHom b ∈ w023991.range := by
    intro b
    obtain ⟨m, F, hF, hbF⟩ := hB b
    let s : Submonoid.powers h' := ⟨h' ^ m, m, rfl⟩
    refine ⟨IsLocalization.mk' L (⟨F, hF⟩ : w666587 g M) s, ?_⟩
    have hs := congrArg ψ (IsLocalization.mk'_spec L (⟨F, hF⟩ : w666587 g M) s)
    rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hs
    have w462571 : φ (s : w666587 g M) = φ h' ^ m := map_pow φ h' m
    rw [w462571] at hs
    refine mul_right_cancel₀ (pow_ne_zero m w362033) ?_
    exact hs.trans hbF.symm
  calc Algebra.trdeg ℚ B ≤ Algebra.trdeg ℚ w023991.range :=
        trdeg_le_of_injective (((algebraMap B (w660187 g)).toRatAlgHom).codRestrict _ hmem)
          fun a b e => hinj (congrArg Subtype.val e)
    _ = Algebra.trdeg ℚ L := (AlgEquiv.ofInjective w023991 hψ).trdeg_eq.symm
    _ = Algebra.trdeg ℚ (w666587 g M) := w250409 hh'

theorem w540182 {R K : Type} [CommRing R] [Field K] [Algebra R K] (h : R) {N : ℕ}
    (hN : (N : K) ≠ 0) : v108557 K h ≤ v108557 K ((N : R) * h) := by
  refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_)
  have e : (algebraMap R K h)⁻¹ = algebraMap R K (N : R) * (algebraMap R K ((N : R) * h))⁻¹ := by
    rw [map_mul, map_natCast, mul_inv, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  rw [SetLike.mem_coe, e]
  exact mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)

theorem w327680 {R K : Type} [CommRing R] [Field K] [Algebra R K] (h : R) {N : ℕ}
    (hN : (N : K) ≠ 0) {t : K} (ht : t ∈ v108557 K ((N : R) * h)) : ∃ k : ℕ, t * (N : K) ^ k ∈ v108557 K h := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    refine ⟨1, ?_⟩
    have e : x * (N : K) ^ 1 = (algebraMap R K h)⁻¹ := by
      rw [hx, pow_one, map_mul, map_natCast, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
    rw [e]
    exact Algebra.subset_adjoin rfl
  | algebraMap r => exact ⟨0, by rw [pow_zero, mul_one]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x z _ _ hx hz =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hz
    refine ⟨k + l, ?_⟩
    have e : (x + z) * (N : K) ^ (k + l) = x * (N : K) ^ k * (N : K) ^ l + z * (N : K) ^ l * (N : K) ^ k := by
      ring
    have w194011 : (N : K) ∈ v108557 K h := by
      rw [← map_natCast (algebraMap R K)]
      exact Subalgebra.algebraMap_mem _ _
    rw [e]
    exact add_mem (mul_mem hk (pow_mem w194011 l)) (mul_mem hl (pow_mem w194011 k))
  | mul x z _ _ hx hz =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hz
    refine ⟨k + l, ?_⟩
    have e : x * z * (N : K) ^ (k + l) = x * (N : K) ^ k * (z * (N : K) ^ l) := by ring
    rw [e]
    exact mul_mem hk hl

theorem w894224 (F : w034115 g) :
    w415910 g (algebraMap (w034115 g) (w951984 g) F) = w837711 g F :=
  IsFractionRing.lift_algebraMap _ _

theorem w510949 {κ : Type} [Fintype κ] (n : κ → ℤ) (F : κ → w034115 g) :
    w415910 g (∑ i, (n i : w951984 g) * algebraMap (w034115 g) (w951984 g) (F i)) =
      w837711 g (∑ i, (n i : w034115 g) * F i) := by
  have e : (∑ i, (n i : w951984 g) * algebraMap (w034115 g) (w951984 g) (F i)) =
      algebraMap (w034115 g) (FractionRing (w034115 g)) (∑ i, (n i : w034115 g) * F i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_intCast]
    rfl
  exact (congrArg (w415910 g) e).trans (IsFractionRing.lift_algebraMap _ _)

theorem w436613 (c : ℕ) (F : w034115 g) :
    w415910 g ((c : w951984 g) * algebraMap (w034115 g) (w951984 g) F) = c * w837711 g F := by
  have e : (c : w951984 g) * algebraMap (w034115 g) (w951984 g) F =
      algebraMap (w034115 g) (FractionRing (w034115 g)) ((c : w034115 g) * F) := by
    rw [map_mul, map_natCast]
    rfl
  exact (congrArg (w415910 g) e).trans ((IsFractionRing.lift_algebraMap _ _).trans (by simp))

theorem w651927.w034673 (T : w651927 g M) (N : ℕ) (k : Fin T.r) :
    Algebra.FiniteType ℤ (T.w613535 N k) := by
  have : Algebra.FiniteType ℤ T.cone.w708171 := inferInstance
  have : Algebra.FiniteType T.cone.w708171 (T.w613535 N k) := by
    unfold w651927.w613535 v108557
    exact Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton _)
  exact Algebra.FiniteType.trans (S := T.cone.w708171) inferInstance inferInstance

theorem w613031.w365273 {c : ℕ} {B : Type} [CommRing B] [Algebra B (w660187 g)] [Algebra ℚ B]
    [Algebra.FiniteType ℚ B] (hM : 0 < M) (h2 : 2 ∣ M) (ht : w555918 g M) (T : w613031 g M c B)
    {h : w034115 g} (hh : h ∈ w666587 g M) (hh₀ : h ≠ 0)
    (hB : ∀ x : w660187 g, x ∈ (algebraMap B (w660187 g)).range ↔
      ∃ (m : ℕ) (F : w034115 g), F ∈ w666587 g M ∧ x * w837711 g h ^ m = w837711 g F)
    (W : Frame g M → B) (hW : ∀ f, algebraMap B (w660187 g) (W f) = w837711 g (w725268 M f))
    (w477261 : Ideal.span (Set.range W) = ⊤) (P : w126505 B (w935068 g M) g (w907575 M))
    (hP : ∀ j f, P.deriv j f = w895158 j f) :
    w164717 B (w907575 (g := g) M) ∧ ∀ a, P.v577474 a := by
  have hBK : Function.Injective (algebraMap B (w660187 g)) := T.injective
  have : FaithfulSMul B (w660187 g) := (faithfulSMul_iff_algebraMap_injective _ _).2 hBK
  have hW' : ∀ f : Frame g M, w837711 g (w725268 M f) ∈ (algebraMap B (w660187 g)).range :=
    fun f => ⟨W f, hW f⟩
  have w371273 : Algebra.trdeg ℚ B ≤ Fintype.card (w594081 g) :=
    (w269467 hBK hh hh₀ fun b => (hB _).1 ⟨b, rfl⟩).trans ht
  have htc : ∀ a, Algebra.trdeg B (w667821 B (w907575 (g := g) M) a) ≤ g := fun a =>
    w667543 (C := (M ^ 2) ^ g) (w558969 M) (fun m hm => by
      have := T.w126316 hM h2 hm
      rwa [mul_pow, mul_comm] at this) a
  have H : ∀ a, Algebra.Smooth B (w667821 B (w907575 (g := g) M) a) ∧ P.v577474 a := by
    intro a
    choose E hEF w131366 using fun (l : Frame g M) (i : w594081 g) => T.w415753 hM h2 hW' l i a
    refine P.w728849 (w558969 M) a (fun l s => T.null (l s)) W w477261
      (fun l i => (E l i).restrictScalars ℚ) ?_ ?_ (fun l i b => w131366 l i b) w371273 (htc a)
    · intro l i j
      simp only [Derivation.coe_restrictScalars, T.w332612, hEF]
      split_ifs with hij
      · subst hij
        rw [Function.update_eq_self, hW]
        rfl
      · rw [w283407 l hij, map_zero]
    · intro l i b
      exact w328954 hh hB l i (E l i) (hEF l i) ⟨b, rfl⟩
  exact ⟨fun a => (H a).1, fun a => (H a).2⟩

theorem w068205 {R K ι : Type} [CommRing R] [IsNoetherianRing R] [Field K] [CharZero K]
    [Algebra R K] [Finite ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) {y : ι → K}
    (hs : w164717 (w201531 (v108557 K h) K) y) :
    ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ N : ℕ, 0 < N → N₁ ∣ N → w164717 (v108557 K ((N : R) * h)) y := by
  classical
  have := Fintype.ofFinite ι
  have := (faithfulSMul_iff_algebraMap_injective (v108557 K h) K).2 fun a b e => Subtype.ext e
  have : Algebra.FiniteType R (v108557 K h) := by
    unfold v108557
    exact Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton _)
  have : IsNoetherianRing (v108557 K h) := Algebra.FiniteType.isNoetherianRing R _
  have : IsScalarTower (v108557 K h) (w201531 (v108557 K h) K) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  choose a ha H using fun c => w609714 (B := v108557 K h) (B' := w201531 (v108557 K h) K)
    (Algebra.algebraMapSubmonoid (v108557 K h) (nonZeroDivisors ℤ)) y c (hs c)
  choose n hn hna using ha
  refine ⟨∏ c, (n c).natAbs, Finset.prod_pos fun c _ => Int.natAbs_pos.2 (nonZeroDivisors.ne_zero (hn c)), ?_⟩
  intro N hN hdvd c
  have hh' : algebraMap R K h ≠ 0 := (map_ne_zero_iff _ hinj).2 hh
  have w076243 : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hle := w540182 (K := K) h w076243
  let _ : Algebra (v108557 K h) (v108557 K ((N : R) * h)) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (v108557 K h) (v108557 K ((N : R) * h)) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcoe : ∀ b : v108557 K h, ((algebraMap (v108557 K h) (v108557 K ((N : R) * h)) b : v108557 K ((N : R) * h)) : K) = b :=
    fun _ => rfl
  have w070485 : IsUnit (N : v108557 K ((N : R) * h)) := by
    have hmem : algebraMap R K h * (algebraMap R K ((N : R) * h))⁻¹ ∈ v108557 K ((N : R) * h) :=
      mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    change (N : K) * (algebraMap R K h * (algebraMap R K ((N : R) * h))⁻¹) = 1
    rw [map_mul, map_natCast]
    field_simp
  have : IsLocalization (Submonoid.powers (N : v108557 K h)) (v108557 K ((N : R) * h)) := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      rw [map_pow, map_natCast]
      exact w070485.pow k
    · intro z
      obtain ⟨k, hk⟩ := w327680 h w076243 z.2
      refine ⟨(⟨_, hk⟩, ⟨(N : v108557 K h) ^ k, k, rfl⟩), Subtype.ext ?_⟩
      change (z : K) * ((algebraMap (v108557 K h) (v108557 K ((N : R) * h)) ((N : v108557 K h) ^ k) : v108557 K ((N : R) * h)) : K) = _
      rw [hcoe]
      rfl
    · intro x z e
      exact ⟨1, by rw [(Subalgebra.inclusion_injective hle) e]⟩
  refine H c (Submonoid.powers (N : v108557 K h)) (v108557 K ((N : R) * h)) ?_
  rw [← hna c, eq_intCast, map_intCast]
  obtain ⟨k, hk⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2
    ((Finset.dvd_prod_of_mem (fun c => (n c).natAbs) (Finset.mem_univ c)).trans hdvd))
  have e : (N : v108557 K ((N : R) * h)) = (n c : v108557 K ((N : R) * h)) * (k : v108557 K ((N : R) * h)) := by
    have := congrArg (fun z : ℤ => (z : v108557 K ((N : R) * h))) hk
    push_cast at this
    exact this
  exact isUnit_of_mul_isUnit_left (e ▸ w070485)

namespace w651927

variable (T : w651927 g M)

theorem w895776 (hM : 0 < M) (h2 : 2 ∣ M) (ht : w555918 g M) {N : ℕ} (hN : 0 < N)
    (h : 2 * T.N₀ ∣ N) (k : Fin T.r)
    (P : w126505 (T.w007564 N k) (w935068 g M) g (w907575 M))
    (hP : ∀ j f, P.deriv j f = w895158 j f) :
    w164717 (T.w007564 N k) (w907575 (g := g) M) ∧ ∀ a, P.v577474 a := by
  obtain ⟨w442759⟩ := T.w952974 hN h k
  obtain ⟨n, -, hn⟩ := T.w042816 k
  set h₀ : w034115 g := ∑ σ, (n σ : w034115 g) * (w890875 M σ).1 with w810666
  have hρ : w415910 g (T.ρ (T.ch k)) = w837711 g h₀ := by
    rw [hn, w810666]
    exact w510949 n fun σ => (w890875 M σ).1
  have hh : h₀ ∈ w666587 g M :=
    sum_mem fun σ _ => mul_mem (intCast_mem _ _) (w890875 M σ).2
  have hh₀ : h₀ ≠ 0 := by
    intro h0
    have h1 : T.ρ (T.ch k) = 0 := (w415910 g).injective (by rw [hρ, h0, map_zero]; exact (map_zero (w415910 g)).symm)
    apply T.v983474 hN k
    rw [w651927.v796865, Ideal.Quotient.eq_zero_iff_mem, ← T.w442869, RingHom.mem_ker, map_mul, h1, mul_zero]
  have hB : ∀ x : w660187 g, x ∈ (algebraMap (T.w007564 N k) (w660187 g)).range ↔
      ∃ (m : ℕ) (F : w034115 g), F ∈ w666587 g M ∧ x * w837711 g h₀ ^ m = w837711 g F := by
    intro x
    rw [← hρ, ← T.w408967 hN k]
    exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hc : (T.c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 T.w444814.ne'
  let W : Frame g M → T.w007564 N k := fun f => algebraMap ℚ (T.w007564 N k) (T.c : ℚ)⁻¹ *
    algebraMap (T.w613535 N k) (T.w007564 N k)
      (algebraMap T.cone.w708171 (T.w613535 N k) (T.cone.w353766 (T.cone.W (T.w322887.symm f))))
  have hW : ∀ f, algebraMap (T.w007564 N k) (w660187 g) (W f) = w837711 g (w725268 M f) := by
    intro f
    have e : algebraMap (T.w007564 N k) (w660187 g) (W f) = algebraMap ℚ (w660187 g) (T.c : ℚ)⁻¹ *
        algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.cone.W (T.w322887.symm f))) := by
      rw [map_mul, ← IsScalarTower.algebraMap_apply]
      rfl
    have w982931 : (T.c : w660187 g) ≠ 0 := Nat.cast_ne_zero.2 T.w444814.ne'
    rw [e, T.w968783, T.w426594, Equiv.apply_symm_apply, w436613, map_inv₀, map_natCast,
      ← mul_assoc, inv_mul_cancel₀ w982931, one_mul]
  have w477261 : Ideal.span (Set.range W) = ⊤ := by
    have h1 := congrArg (Ideal.map (algebraMap (T.w613535 N k) (T.w007564 N k)))
      (T.w942526 hN ((dvd_mul_left T.N₀ 2).trans h) k)
    rw [Ideal.map_span, Ideal.map_top] at h1
    rw [eq_top_iff, ← h1, Ideal.span_le]
    rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
    have e : algebraMap (T.w613535 N k) (T.w007564 N k)
        (algebraMap T.cone.w708171 (T.w613535 N k) (T.cone.w353766 (T.cone.W φ))) =
        algebraMap ℚ (T.w007564 N k) (T.c : ℚ) * W (T.w322887 φ) := by
      simp only [W, Equiv.symm_apply_apply, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
  have := T.w034673 N k
  exact w442759.w365273 hM h2 ht hh hh₀ hB W hW w477261 P hP

theorem w323240 (hM : 0 < M) (h2 : 2 ∣ M) (ht : w555918 g M) :
    ∃ N : ℕ, 0 < N ∧ 2 * T.N₀ ∣ N ∧ ∀ k : Fin T.r, w164717 (T.w613535 N k) (w907575 (g := g) M) := by
  have hN₀ : 0 < 2 * T.N₀ := Nat.mul_pos two_pos T.w578742
  have hR : ∀ k, w164717 (T.w007564 (2 * T.N₀) k) (w907575 (g := g) M) := fun k => by
    obtain ⟨w442759⟩ := T.w952974 hN₀ dvd_rfl k
    obtain ⟨P, hP, -⟩ := w442759.w917917 hM h2
    exact (T.w895776 hM h2 ht hN₀ dvd_rfl k P hP).1
  choose N₁ hN₁ H using fun k => w068205 (R := T.cone.w708171) T.v598205
    (T.v983474 hN₀ k) (hR k)
  have w728137 : 0 < ∏ l, N₁ l := Finset.prod_pos fun l _ => hN₁ l
  refine ⟨(∏ l, N₁ l) * (2 * T.N₀), Nat.mul_pos w728137 hN₀, dvd_mul_left _ _, fun k => ?_⟩
  have e : T.v796865 ((∏ l, N₁ l) * (2 * T.N₀)) k =
      ((∏ l, N₁ l : ℕ) : T.cone.w708171) * T.v796865 (2 * T.N₀) k := by
    simp only [w651927.v796865, Nat.cast_mul, mul_assoc, map_mul]
    congr 1
  show w164717 (v108557 (w660187 g) (T.v796865 _ k)) _
  rw [e]
  exact H k _ w728137 (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))

end w651927

end w439130.w611278

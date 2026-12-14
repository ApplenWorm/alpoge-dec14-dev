import Mathlib
import P.M33870
import P.M96595
import P.M43736
import P.M75715
import P.M78815
import P.M03399
import P.M78813
import P.M01647
import P.M15976
import P.M09664
import P.M50553
import P.M67078
import P.M50327
import P.M31908

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma w944978 {L' : Type} [Field L'] [NumberField L'] {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (a b : ℕ) : ζ ^ a = ζ ^ b ↔ ((a : ZMod Q) = b) := by
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨Q, hQ, hζ.pow_eq_one⟩
  rw [ZMod.natCast_eq_natCast_iff, hζ.eq_orderOf]
  exact hfin.pow_eq_pow_iff_modEq

private lemma w313837 {R : Type} [CommRing R] [IsDomain R] (I J : Ideal R) (hI : I ≠ ⊥)
    (w513829 : J ≠ ⊥) : I * J ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot] at hI w513829 ⊢
  exact mul_ne_zero hI w513829

private lemma w655236 {G : Type} [Group G] [Finite G] [IsCyclic G] (x y : G)
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hx1 : x ≠ 1) (hy1 : y ≠ 1) : x = y := by
  classical
  have := Fintype.ofFinite G
  have hle := IsCyclic.card_pow_eq_one_le (α := G) (n := 2) (by norm_num)
  by_contra hxy
  have hsub : ({1, x, y} : Finset G) ⊆ Finset.univ.filter (fun a : G => a ^ 2 = 1) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [hx, hy]
  have hcard : ({1, x, y} : Finset G).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hx1, Ne.symm hy1⟩
  have h3 := Finset.card_le_card hsub
  have h4 : (Finset.univ.filter (fun a : G => a ^ 2 = 1)).card ≤ 2 := by convert hle
  omega

theorem w318161 (hH : w632576) (h₁ : w603684) (h₂ : w854414)
    {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) :
    ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧ (∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ w988379 K L p)) ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ → ∀ v ∈ w685162 K L, ∃ b : 𝓞 K, b ≠ 0 ∧ b - 1 ∈ m ∧
        embedding_of_isReal v.2 (b : K) < 0 ∧
        (∀ w ∈ w685162 K L, w ≠ v → 0 < embedding_of_isReal w.2 (b : K)) ∧
        w484103 K L ψ (Ideal.span {b}) = -1 := by
  classical
  have hab : ∀ a b : Gal(L/K), a * b = b * a := fun a b => hψ (by rw [map_mul, map_mul, mul_comm])
  have hcyc : IsCyclic Gal(L/K) := w154471 ψ hψ
  obtain ⟨m₀, hm₀, w238926, -⟩ := h₁ K L hcyc
  refine ⟨m₀, hm₀, w238926, ?_⟩
  intro m hm w172518 v w573381
  obtain ⟨g₀, hg₀⟩ := hcyc.exists_generator
  have w281617 : orderOf g₀ = Nat.card Gal(L/K) := orderOf_eq_card_of_forall_mem_zpowers hg₀
  have w143865 : 0 < orderOf g₀ := orderOf_pos g₀
  obtain ⟨q₀, hq₀, -, w517015, u, hu, hfu⟩ := w579633 hab g₀ (𝔞 := ⊤) top_ne_bot
  have w203449 : orderOf (v254319 K L q₀) = orderOf g₀ := by rw [hfu]; exact hu.symm.orderOf_pow
  have w639283 : q₀ ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField hq₀ (NumberField.RingOfIntegers.not_isField K)
  have hN₀ : 2 ≤ Ideal.absNorm q₀ := by
    have h0 : Ideal.absNorm q₀ ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    have h1 : Ideal.absNorm q₀ ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact hq₀.ne_top
    omega
  obtain ⟨Q, hQ, -, w314142, j, hj, w472461⟩ := w407007 hN₀ w143865 2
  have w307765 : 0 < Q := hQ.pos
  have : Fact Q.Prime := ⟨hQ⟩
  have w834583 : (Q : 𝓞 K) ∉ q₀ := by
    intro hmem
    have hN : ((Ideal.absNorm q₀ : ℕ) : 𝓞 K) ∈ q₀ := Ideal.absNorm_mem q₀
    obtain ⟨a, b, w812807⟩ :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hQ).mpr w314142)
    have h1 : (((a * Q + b * Ideal.absNorm q₀ : ℤ)) : 𝓞 K) ∈ q₀ := by
      push_cast
      exact q₀.add_mem (q₀.mul_mem_left _ hmem) (q₀.mul_mem_left _ hN)
    rw [w812807, Int.cast_one] at h1
    exact hq₀.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  obtain ⟨L', _, _, _, _, _, _, ζ, hζ, w363334, hunr⟩ :=
    w095519 (K := K) (L := L) hQ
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
  have w219529 := hunr q₀ hq₀ w834583 w517015
  obtain ⟨w617340, w164261⟩ := w675391 hζ w363334 hab hab' hq₀ w834583 w517015 w219529
  have w612022 : ∀ k : ℕ, v254319 K L' q₀ ^ k • ζ = ζ ^ (Ideal.absNorm q₀) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, w164261, smul_pow', ih, ← pow_mul, ← pow_succ]
  have hres : ∀ k : ℕ, (v254319 K L' q₀ ^ k).restrictNormal L = v254319 K L q₀ ^ k := by
    intro k
    change AlgEquiv.restrictNormalHom L (v254319 K L' q₀ ^ k) = _
    rw [map_pow]
    exact congrArg (· ^ k) w617340
  obtain ⟨φ, c, hφ, hconj, w746200, w009678⟩ := w531875 (L' := L') w307765 hζ v w573381
  obtain ⟨k, hk⟩ : 2 ∣ orderOf g₀ := by
    rw [w281617, ← w009678]; exact orderOf_dvd_natCard _
  have w532320 : 0 < k := by omega
  have hj1 : j % 2 = 1 := Nat.odd_iff.mp hj
  have hj0 : 0 < j := by omega
  have w426388 : (v254319 K L q₀ ^ (k * j)) ^ 2 = 1 := by
    rw [← pow_mul, show k * j * 2 = orderOf (v254319 K L q₀) * j by rw [w203449, hk]; ring, pow_mul,
      pow_orderOf_eq_one, one_pow]
  have w628535 : v254319 K L q₀ ^ (k * j) ≠ 1 := by
    intro h1
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [w203449, hk] at hd
    obtain ⟨t, ht⟩ := hd
    have : j = 2 * t := by
      have h2 : k * j = k * (2 * t) := by rw [ht]; ring
      exact Nat.eq_of_mul_eq_mul_left w532320 h2
    omega
  have w078799 : (c.restrictNormal L) ^ 2 = 1 := by rw [← w009678]; exact pow_orderOf_eq_one _
  have w336675 : c.restrictNormal L ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at w009678; omega
  have w916902 : c.restrictNormal L = v254319 K L q₀ ^ (k * j) :=
    w655236 _ _ w078799 w426388 w336675 w628535
  have hx2 : (((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ (k * j)) ^ 2 = 1 := by
    rw [← pow_mul, show k * j * 2 = orderOf ((Ideal.absNorm q₀ : ℕ) : ZMod Q) by rw [w472461, hk]; ring,
      pow_orderOf_eq_one]
  have hx1 : ((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ (k * j) ≠ 1 := by
    intro h1
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [w472461, hk] at hd
    have := Nat.le_of_dvd (by positivity) hd
    nlinarith
  have hx : ((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ (k * j) = -1 := by
    rw [pow_two] at hx2
    rcases mul_self_eq_one_iff.mp hx2 with h | h
    · exact absurd h hx1
    · exact h
  have w651032 : ((Q - 1 : ℕ) : ZMod Q) = -1 := by
    rw [Nat.cast_sub hQ.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hcF : c = v254319 K L' q₀ ^ (k * j) := by
    refine w811543 hζ w363334 ?_ ?_
    · rw [hres, w916902]
    · rw [w746200, w612022, w944978 hζ w307765, Nat.cast_pow, hx, w651032]
  set H : Subgroup Gal(L'/K) := Subgroup.zpowers (v254319 K L' q₀) with w736681
  set E := IntermediateField.fixedField H with w730890
  have w702812 : c ∈ H := by rw [hcF]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  have hw₀ := w526571 H φ c hconj w702812
  set w₀ : InfinitePlace E := InfinitePlace.mk (φ.comp (algebraMap E L')) with w693455
  have w890594 : w₀.comap (algebraMap K E) = v.1 := by
    rw [w693455, InfinitePlace.comap_mk, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, hφ,
      InfinitePlace.mk_embedding]
  have w015511 : (Q : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne_zero
  have w547204 : Ideal.span {(Q : 𝓞 E)} * m.map (algebraMap (𝓞 K) (𝓞 E)) ≠ ⊥ :=
    w313837 _ _ (by rwa [Ne, Ideal.span_singleton_eq_bot]) (Ideal.map_ne_bot_of_ne_bot hm)
  obtain ⟨γ, w528902, w591162, w999157, w077928⟩ := w249944 w547204 w₀ hw₀
  have w032344 : γ - 1 ∈ Ideal.span {(Q : 𝓞 E)} := Ideal.mul_le_left w591162
  have w418518 : γ - 1 ∈ m.map (algebraMap (𝓞 K) (𝓞 E)) := Ideal.mul_le_right w591162
  have hb1 : Algebra.intNorm (𝓞 K) (𝓞 E) γ - 1 ∈ m := w228202 m w418518
  have w791419 : ((Algebra.intNorm (𝓞 K) (𝓞 E) γ : 𝓞 K) : K) = Algebra.norm K (γ : E) :=
    Algebra.algebraMap_intNorm (A := 𝓞 K) (K := K) (L := E) (B := 𝓞 E) γ
  have w270452 : (γ : E) ≠ 0 := by exact_mod_cast w528902
  have w997474 := w701541 (K := K) w270452 w₀ hw₀ w999157 w077928
  have hbv : embedding_of_isReal v.2 ((Algebra.intNorm (𝓞 K) (𝓞 E) γ : 𝓞 K) : K) < 0 := by
    rw [w791419]; exact (w997474 v.1 v.2).1 w890594
  have hbw : ∀ w ∈ w685162 K L, w ≠ v →
      0 < embedding_of_isReal w.2 ((Algebra.intNorm (𝓞 K) (𝓞 E) γ : 𝓞 K) : K) := by
    intro w _ hwv
    rw [w791419]
    exact (w997474 w.1 w.2).2 (by rw [w890594]; exact fun h => hwv (Subtype.ext h.symm))
  have w055743 : Algebra.intNorm (𝓞 K) (𝓞 E) γ ≠ 0 := by
    intro h
    rw [h] at hbv
    simp at hbv
  have w902439 : Ideal.span {γ} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have w417636 : IsCoprime (Ideal.span {γ}) (Ideal.span {(Q : 𝓞 E)}) := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    have h1 : (1 : 𝓞 E) = γ - (γ - 1) := by ring
    rw [h1]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self γ))
      (Ideal.mem_sup_right w032344)
  have w012603 : ∀ P : Ideal (𝓞 E), P.IsMaximal → Ideal.span {γ} ≤ P →
      ¬ w988379 K L' (P.under (𝓞 K)) := by
    intro P hP w241438 w092302
    have w065296 : γ ∈ P := w241438 (Ideal.mem_span_singleton_self γ)
    have w271331 : (P.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under _ _
    have h1 : γ - 1 ∈ P := by
      by_cases hQp : (Q : 𝓞 K) ∈ P.under (𝓞 K)
      · have hQP : (Q : 𝓞 E) ∈ P := by
          have h2 : algebraMap (𝓞 K) (𝓞 E) (Q : 𝓞 K) ∈ P := hQp
          rwa [map_natCast] at h2
        exact (Ideal.span_singleton_le_iff_mem P).mpr hQP w032344
      · have hL : w988379 K L (P.under (𝓞 K)) := by
          by_contra w607361
          exact hunr _ w271331 hQp w607361 w092302
        have hmp : m ≤ P.under (𝓞 K) := w172518.trans ((w238926 _ w271331).mpr hL)
        exact Ideal.map_le_iff_le_comap.mpr hmp w418518
    have h3 := P.sub_mem w065296 h1
    rw [sub_sub_cancel] at h3
    exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr h3)
  obtain ⟨g, w353685, w816233⟩ := w456388 (K := K) (E := E) (L := L) (L' := L') hab' ψ
    hζ.pow_eq_one w902439 w417636 w012603
  rw [Ideal.relNorm_singleton] at w353685
  have w706442 := w629945 w528902 w032344 w₀ hw₀ w999157 w077928
  have hfix : IntermediateField.fixingSubgroup E = H := IntermediateField.fixingSubgroup_fixedField H
  have w429106 : g.restrictScalars K ∈ H := by
    rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    exact g.commutes ⟨z, hz⟩
  have w845691 : (g.restrictScalars K) • ζ = c • ζ := by
    change g • ζ = c • ζ
    rw [w816233, w746200, w944978 hζ w307765, w706442, w651032]
  obtain ⟨t, ht⟩ := (mem_powers_iff_mem_zpowers).mpr (H.mul_mem (H.inv_mem w702812) w429106)
  have ht' : v254319 K L' q₀ ^ t = c⁻¹ * g.restrictScalars K := ht
  have w955043 : v254319 K L' q₀ ^ t • ζ = ζ := by
    rw [ht', mul_smul, w845691, inv_smul_smul]
  have w744165 : ((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ t = 1 := by
    rw [w612022] at w955043
    have h2 : ζ ^ (Ideal.absNorm q₀) ^ t = ζ ^ 1 := by rw [pow_one]; exact w955043
    have h3 := (w944978 hζ w307765 _ _).mp h2
    rwa [Nat.cast_pow, Nat.cast_one] at h3
  have w795788 : v254319 K L q₀ ^ t = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [w203449]
    have hd := orderOf_dvd_of_pow_eq_one w744165
    rw [w472461] at hd
    exact (Nat.dvd_mul_right _ _).trans hd
  have w036682 : AlgEquiv.restrictNormalHom L c = AlgEquiv.restrictNormalHom L (g.restrictScalars K) := by
    have h1 : AlgEquiv.restrictNormalHom L (c⁻¹ * g.restrictScalars K) = 1 := by
      rw [← ht']
      exact (hres t).trans w795788
    rwa [map_mul, map_inv, inv_mul_eq_one] at h1
  refine ⟨Algebra.intNorm (𝓞 K) (𝓞 E) γ, w055743, hb1, hbv, hbw, ?_⟩
  rw [w353685]
  change ((ψ (AlgEquiv.restrictNormalHom L (g.restrictScalars K)) : ℂˣ) : ℂ) = -1
  rw [← w036682]
  exact w638042 ψ hψ w009678

end

end w507089

end v648205

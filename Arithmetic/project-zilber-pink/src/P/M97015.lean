import Mathlib
import P.M96860
import P.M20525

set_option autoImplicit false
noncomputable section
namespace w581521.w851932
open Matrix Polynomial w063846
open w692049 (w793557 w277309 Eqv v080436 w269440)
open Top.w959494
open Top (w559729)
open w380013 (w871026 w036862)


theorem w471947 {m : ℕ} {A : w427199 m ℂ} {z : w295602 m ℂ} {b : ℂ} (h : A *ᵥ z = b • z) (Q : ℚ[X]) :
    aeval A Q *ᵥ z = aeval b Q • z := by
  refine Polynomial.induction_on Q (fun c => ?_) (fun P Q hP hQ => ?_) (fun k c ih => ?_)
  · rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [Matrix.smul_mulVec, one_mulVec, algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, add_smul, hP, hQ]
  · have e : C c * Polynomial.X ^ (k + 1) = (C c * Polynomial.X ^ k) * Polynomial.X := by ring
    rw [e, map_mul, map_mul (aeval b), aeval_X, aeval_X, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, mul_comm]

theorem w373912 {p : ℕ} (v : w793557 p) {t s : ℂ} (ht : v.ν t ≤ 1) (hs : v.ν s ≤ 1) (h : v.ν (t - s) < 1) (m : ℕ) :
    v.ν (t ^ m - s ^ m) < 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : t ^ (m + 1) - s ^ (m + 1) = t * (t ^ m - s ^ m) + (t - s) * s ^ m := by ring
    rw [e]
    refine w042047 v.w173738 ?_ ?_
    · rw [map_mul]; exact (mul_le_of_le_one_left (v.ν.nonneg _) ht).trans_lt ih
    · rw [map_mul, map_pow]; exact (mul_le_of_le_one_right (v.ν.nonneg _) (pow_le_one₀ (v.ν.nonneg _) hs)).trans_lt h

theorem w584749 {p : ℕ} (v : w793557 p) (f : ℕ) (a : ℂ) (ha : v.ν a ≤ 1) :
    v.ν ((v.σ ^ f) a - a ^ p ^ f) < 1 ∧ v.ν ((v.σ ^ f) a) = v.ν a := by
  induction f with
  | zero => exact ⟨by simp, rfl⟩
  | succ f ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : (v.σ ^ (f + 1)) a = v.σ ((v.σ ^ f) a) := by rw [pow_succ']; rfl
    have t1 : v.ν ((v.σ ^ f) a) ≤ 1 := h2 ▸ ha
    have s1 : v.ν (a ^ p ^ f) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ (v.ν.nonneg _) ha
    refine ⟨?_, by rw [e, (v.fr _).1, h2]⟩
    have e2 : (v.σ ^ (f + 1)) a - a ^ p ^ (f + 1) =
        (v.σ ((v.σ ^ f) a) - ((v.σ ^ f) a) ^ p) + (((v.σ ^ f) a) ^ p - (a ^ p ^ f) ^ p) := by
      rw [e, pow_succ, pow_mul]; ring
    rw [e2]
    exact w042047 v.w173738 ((v.fr _).2 t1) (w373912 v t1 s1 h1 p)

theorem w710322 {p : ℕ} (v : w793557 p) {f : ℕ} (w085608 : 0 < f) : w365625 v f (v.σ ^ f) :=
  ⟨w085608, fun a _ ha => (w584749 v f a ha).1⟩


theorem w510956 {K : Type} [Field K] [Algebra K ℂ] {m : ℕ} {A : w427199 m ℂ} {z : w295602 m ℂ} {b : ℂ} (h : A *ᵥ z = b • z)
    (Q : K[X]) : aeval A Q *ᵥ z = aeval b Q • z := by
  refine Polynomial.induction_on Q (fun c => ?_) (fun P Q hP hQ => ?_) (fun k c ih => ?_)
  · rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [Matrix.smul_mulVec, one_mulVec, algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, add_smul, hP, hQ]
  · have e : C c * Polynomial.X ^ (k + 1) = (C c * Polynomial.X ^ k) * Polynomial.X := by ring
    rw [e, map_mul, map_mul (aeval b), aeval_X, aeval_X, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, mul_comm]

theorem w569306 {m : ℕ} (M : w427199 m ℚ) (Q : ℚ[X]) : w933418.v083616 (aeval M Q) = aeval (w933418.v083616 M) Q := by
  have h : ∀ N : w427199 m ℚ, w933418.v083616 N = (Algebra.ofId ℚ ℂ).mapMatrix N := fun N => by
    ext i j; exact (eq_ratCast (algebraMap ℚ ℂ) (N i j)).symm
  rw [h, h, aeval_algHom_apply]

theorem w945018 {m : ℕ} (δ₀ : w427199 m ℚ) {b : ℂ} (hb : b ∈ w022064 δ₀) : ∃ z : w295602 m ℂ, z ≠ 0 ∧ w933418.v083616 δ₀ *ᵥ z = b • z := by
  have hm : aeval b (minpoly ℚ δ₀) = 0 := (mem_rootSet.1 hb).2
  have hc : aeval b (charpoly δ₀) = 0 := by
    obtain ⟨r, hr⟩ := Matrix.minpoly_dvd_charpoly δ₀
    rw [hr, map_mul, hm, zero_mul]
  have e1 : δ₀.map (algebraMap ℚ ℂ) = w933418.v083616 δ₀ := Matrix.ext fun i j => eq_ratCast (algebraMap ℚ ℂ) (δ₀ i j)
  have : (scalar (Fin m) b - w933418.v083616 δ₀).det = 0 := by
    rw [← eval_charpoly, ← e1, Matrix.charpoly_map, ← hc, aeval_def, eval_map]
  obtain ⟨z, hz, e⟩ := exists_mulVec_eq_zero_iff.2 this
  refine ⟨z, hz, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at e
  rw [← e]
  ext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem w903907 {n : ℕ} (L : w148367 n) {R : Type} [CommRing R] (r : R) (v : w295602 n R) :
    ad L R (r • v) = r • ad L R v := by
  simp only [ad, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem w154816 (D : w063846) (x : w295602 D.n ℝ) : ad D.L ℂ (v337716 x) = (ad D.L ℝ x).map Complex.ofReal := by
  ext i j
  simp [ad, v337716, Matrix.sum_apply, Matrix.map_apply]

theorem w225082 (D : w063846) {𝔱 : w508236 D.n} {x : w295602 D.n ℝ} (hx : x ∈ w398963 𝔱) {δ : w427199 D.n ℚ} (h : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    w343542 δ *ᵥ x = x := by
  have e : ∀ a, w343542 δ *ᵥ w729349 a = w729349 (δ *ᵥ a) := fun a =>
    funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) δ a i).symm
  have : Submodule.span ℝ (w729349 '' (𝔱 : Set (w295602 D.n ℚ))) ≤ LinearMap.eqLocus (w343542 δ).mulVecLin LinearMap.id :=
    Submodule.span_le.2 (by
      rintro _ ⟨a, ha, rfl⟩
      exact LinearMap.mem_eqLocus.2 ((e a).trans (congrArg w729349 (h a ha))))
  exact LinearMap.mem_eqLocus.1 (this hx)

theorem w031033 (D : w063846) {𝔱 : w508236 D.n} {x : w295602 D.n ℝ} (h : w380013.w871026 D 𝔱 x) : D.w296332 x := by
  have le : D.v804134 x ≤ 𝔱 := sInf_le ⟨h.1.2.1, h.1.2.2⟩
  refine ⟨h.1.1, Submodule.span_eq_bot.2 ?_⟩
  rintro z ⟨a, ha, b, hb, rfl⟩
  exact (h.2 b).1 (le hb) a (le ha)

def w297863 (τ : w509195) : IntermediateField ℚ ℂ where
  carrier := {a | τ a = a}
  mul_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; rw [map_mul, ha, hb]
  add_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; rw [map_add, ha, hb]
  algebraMap_mem' r := (w626589 τ).commutes r
  inv_mem' a ha := by simp only [Set.mem_ofPred_eq] at *; rw [map_inv₀, ha]

theorem w774274 {k : w559729} {τ : w509195} : v050344 k τ ↔ k ≤ w297863 τ := ⟨fun h _ m => h _ m, fun h a m => h m⟩

theorem w786911 {m : ℕ} (δ₀ : w427199 m ℚ) : ((minpoly ℚ δ₀).aroots ℂ).toFinset.card ≤ m :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by
    rw [natDegree_map]
    exact (natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly δ₀) (Matrix.charpoly_monic δ₀).ne_zero).trans
      ((Matrix.charpoly_natDegree_eq_dim δ₀).trans (Fintype.card_fin m)).le))

theorem w778043 {m : ℕ} (δ₀ : w427199 m ℚ) (σ : w509195) : v050344 (IntermediateField.adjoin ℚ (w022064 δ₀)) (σ ^ m.factorial) := by
  refine w774274.2 (IntermediateField.adjoin_le_iff.2 fun b hb => ?_)
  have hS : ∀ a ∈ ((minpoly ℚ δ₀).aroots ℂ).toFinset, σ a ∈ ((minpoly ℚ δ₀).aroots ℂ).toFinset := fun a ha => by
    have h1 : a ∈ (minpoly ℚ δ₀).rootSet ℂ := by rw [rootSet_def]; exact_mod_cast ha
    have := v482624 σ h1
    rw [rootSet_def] at this; exact_mod_cast this
  have hb' : b ∈ (minpoly ℚ δ₀).rootSet ℂ := hb
  rw [rootSet_def] at hb'
  exact w443008 (w786911 δ₀) hS (by exact_mod_cast hb')


abbrev w881731 {m : ℕ} (δ₀ : w427199 m ℚ) : Finset ℂ := ((minpoly ℚ δ₀).aroots ℂ).toFinset

theorem w390876 {m : ℕ} {δ₀ : w427199 m ℚ} {b : ℂ} : b ∈ w881731 δ₀ ↔ b ∈ w022064 δ₀ := by
  show _ ↔ b ∈ (minpoly ℚ δ₀).rootSet ℂ
  rw [rootSet_def]; exact_mod_cast Iff.rfl

def w351463 {m : ℕ} (δ₀ : w427199 m ℚ) (Q : ℚ[X]) : ℂ[X] := ∏ b ∈ w881731 δ₀, (Polynomial.X - C (aeval b Q))

theorem w794027 {m : ℕ} (δ₀ : w427199 m ℚ) (hs : (minpoly ℚ δ₀).Separable) (Q : ℚ[X]) :
    aeval (w933418.v083616 (aeval δ₀ Q)) (w351463 δ₀ Q) = 0 := by
  set A := w933418.v083616 δ₀
  set w871141 := (minpoly ℚ δ₀).map (algebraMap ℚ ℂ)
  have hA : aeval A w871141 = 0 := by
    rw [aeval_map_algebraMap, ← w569306, minpoly.aeval]; exact Matrix.map_zero _ Rat.cast_zero
  have mon : w871141.Monic := (minpoly.monic (Matrix.isIntegral δ₀)).map _
  have nd : w871141.roots.Nodup := nodup_roots (hs.map)
  have e : w871141 = ∏ b ∈ w881731 δ₀, (Polynomial.X - C b) := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 nd]
    exact (IsAlgClosed.splits w871141).eq_prod_roots_of_monic mon
  have w269440 : w871141 ∣ (w351463 δ₀ Q).comp (Q.map (algebraMap ℚ ℂ)) := by
    rw [e]
    refine Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C (s := id) Function.injective_id).set_pairwise _)
      fun b hb => dvd_iff_isRoot.2 ?_
    rw [IsRoot, eval_comp, w351463, eval_prod]
    refine Finset.prod_eq_zero hb ?_
    rw [eval_sub, eval_X, eval_C, eval_map_algebraMap, sub_self]
  obtain ⟨r, hr⟩ := w269440
  rw [w569306, ← aeval_map_algebraMap ℂ (w933418.v083616 δ₀) Q, ← aeval_comp, hr, map_mul, hA, zero_mul]

theorem w220877 {m : ℕ} (δ₀ : w427199 m ℚ) (hs : (minpoly ℚ δ₀).Separable) (P : ℚ[X])
    (h : ∀ b ∈ w022064 δ₀, aeval b P ≠ 0) : (aeval δ₀ P).det ≠ 0 := by
  intro hd
  have : (w933418.v083616 (aeval δ₀ P)).det = 0 := by
    rw [show w933418.v083616 (aeval δ₀ P) = (Rat.castHom ℂ).mapMatrix (aeval δ₀ P) from rfl, ← RingHom.map_det, hd, map_zero]
  obtain ⟨z, hz, e⟩ := exists_mulVec_eq_zero_iff.2 this
  have e2 := w510956 (K := ℂ) (show w933418.v083616 (aeval δ₀ P) *ᵥ z = (0 : ℂ) • z by rw [e, zero_smul]) (w351463 δ₀ P)
  rw [w794027 δ₀ hs P, zero_mulVec] at e2
  have w694113 : aeval (0 : ℂ) (w351463 δ₀ P) = 0 := by
    by_contra ne
    exact hz (smul_right_injective _ ne (e2.symm.trans (smul_zero _).symm))
  rw [coe_aeval_eq_eval, w351463, eval_prod, Finset.prod_eq_zero_iff] at w694113
  obtain ⟨b, hb, w033666⟩ := w694113
  rw [eval_sub, eval_X, eval_C, zero_sub, neg_eq_zero] at w033666
  exact h b (w390876.1 hb) w033666


theorem w549639 {m : ℕ} (δ₀ : w427199 m ℚ) (Q : ℚ[X]) (σ : w509195) : (w351463 δ₀ Q).map (σ : ℂ →+* ℂ) = w351463 δ₀ Q := by
  rw [w351463, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]
  refine Finset.prod_bij' (fun b _ => σ b) (fun b _ => σ.symm b) (fun b hb => ?_) (fun b hb => ?_)
    (fun b _ => σ.symm_apply_apply b) (fun b _ => σ.apply_symm_apply b) (fun b _ => ?_)
  · exact w390876.2 (v482624 σ (w390876.1 hb))
  · exact w390876.2 (v482624 σ.symm (w390876.1 hb))
  · show Polynomial.X - C (σ (aeval b Q)) = Polynomial.X - C (aeval (σ b) Q)
    rw [w468006]

theorem w709024 {c : ℂ} (h1 : ∃ r : ℚ, (r : ℂ) = c) (h2 : IsIntegral ℤ c) : ∃ y : ℤ, (y : ℂ) = c := by
  obtain ⟨r, rfl⟩ := h1
  have : IsIntegral ℤ r := (isIntegral_algHom_iff (Rat.castHom ℂ).toIntAlgHom (Rat.cast_injective)).1 h2
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact ⟨y, by rw [← hy]; simp⟩

theorem w546051 {m : ℕ} (δ₀ : w427199 m ℚ) (hs : (minpoly ℚ δ₀).Separable) (Q : ℚ[X])
    (h : ∀ b ∈ w022064 δ₀, IsIntegral ℤ (aeval b Q)) : IsIntegral ℤ (aeval δ₀ Q) := by
  set G := w351463 δ₀ Q
  have mon : G.Monic := monic_prod_of_monic _ _ fun b _ => monic_X_sub_C _
  have w890122 : ∀ n, IsIntegral ℤ (G.coeff n) := by
    have : G ∈ Polynomial.liftsRing (integralClosure ℤ ℂ).toSubring.subtype := by
      refine Subring.prod_mem _ fun b hb => Subring.sub_mem _ ?_ ?_
      · exact (Polynomial.lifts_iff_liftsRing _ _).1 (X_mem_lifts _)
      · exact (Polynomial.lifts_iff_liftsRing _ _).1 (C_mem_lifts (integralClosure ℤ ℂ).toSubring.subtype (⟨aeval b Q, h b (w390876.1 hb)⟩ : (integralClosure ℤ ℂ).toSubring))
    intro n
    obtain ⟨y, hy⟩ := (lifts_iff_coeff_lifts _).1 ((Polynomial.lifts_iff_liftsRing _ _).2 this) n
    rw [← hy]; exact y.2
  have w019542 : ∀ n, ∃ r : ℚ, (r : ℂ) = G.coeff n := fun n => by
    have := w046201 ⊥ (a := G.coeff n) fun σ _ => by
      have e := congrArg (coeff · n) (w549639 δ₀ Q σ)
      simp only [coeff_map] at e
      exact e
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 this
    exact ⟨r, (eq_ratCast (algebraMap ℚ ℂ) r).symm.trans hr⟩
  have w384715 : G ∈ Polynomial.lifts (Int.castRingHom ℂ) := (lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨y, hy⟩ := w709024 (w019542 n) (w890122 n)
    exact ⟨y, by simpa using hy⟩
  obtain ⟨H, hH, -, w954675⟩ := lifts_and_natDegree_eq_and_monic w384715 mon
  refine ⟨H, w954675, ?_⟩
  rw [← aeval_def]
  have inj : Function.Injective (w933418.v083616 : w427199 m ℚ → w427199 m ℂ) := Matrix.map_injective Rat.cast_injective
  refine inj ?_
  calc w933418.v083616 (aeval (aeval δ₀ Q) H) = w933418.v083616 (aeval (aeval δ₀ Q) (H.map (algebraMap ℤ ℚ))) :=
        congrArg w933418.v083616 (aeval_map_algebraMap ℚ (aeval δ₀ Q) H).symm
    _ = aeval (w933418.v083616 (aeval δ₀ Q)) ((H.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ)) :=
        (w569306 _ _).trans (aeval_map_algebraMap ℂ _ _).symm
    _ = aeval (w933418.v083616 (aeval δ₀ Q)) G := by
        rw [Polynomial.map_map, ← hH, show (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _]
    _ = w933418.v083616 0 := by rw [w794027 δ₀ hs Q]; exact (Matrix.map_zero _ Rat.cast_zero).symm


theorem w235968 {p : ℕ} (hp : p.Prime) {r : ℚ}
    (h : ∀ M : ℕ, 0 < M → M.Coprime p → ∃ j : ℕ, ∃ a : ℤ, (p : ℚ) ^ j * r = (M : ℚ) * a) : r = 0 := by
  obtain ⟨j, a0, h0⟩ := h 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨M, hM1, hM⟩ := Nat.exists_infinite_primes (a0.natAbs + p + 1)
  have w073250 : M.Coprime p := (Nat.coprime_primes hM hp).2 (by omega)
  obtain ⟨i, a, h1⟩ := h M hM.pos w073250
  have w918091 : (a0 : ℚ) = (p : ℚ) ^ j * r := by rw [h0]; push_cast; ring
  have e : (p : ℤ) ^ i * a0 = M * ((p : ℤ) ^ j * a) := by
    have : ((p : ℚ) ^ i * a0 : ℚ) = M * ((p : ℚ) ^ j * a) := by
      calc (p : ℚ) ^ i * a0 = (p : ℚ) ^ j * ((p : ℚ) ^ i * r) := by rw [w918091]; ring
        _ = M * ((p : ℚ) ^ j * a) := by rw [h1]; ring
    exact_mod_cast this
  have w269440 : (M : ℤ) ∣ a0 := by
    have c : IsCoprime (M : ℤ) ((p : ℤ) ^ i) := by
      have := Nat.isCoprime_iff_coprime.2 (w073250.pow_right i); push_cast at this; exact this
    exact c.dvd_of_dvd_mul_left ⟨_, e⟩
  have w705938 : a0 = 0 := by
    by_contra ne
    have := Int.natAbs_le_of_dvd_ne_zero w269440 ne
    simp at this; omega
  rw [w705938, Int.cast_zero] at w918091
  exact (mul_eq_zero.1 w918091.symm).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero))

theorem w408636 {n p : ℕ} (hp : p.Prime) {X : w427199 n ℚ} (h : ∀ M, 0 < M → M.Coprime p → Eqv p M X 0) : X = 0 := by
  ext i k
  refine w235968 hp fun M M0 w335936 => ?_
  obtain ⟨j, A, e⟩ := h M M0 w335936
  refine ⟨j, A i k, ?_⟩
  have := congrFun (congrFun e i) k
  simpa [w277309] using this

theorem w275779 {n p M : ℕ} {X Y : w427199 n ℚ} (hX : Eqv p M X 0) (hY : Eqv p M Y 0) : Eqv p M (X + Y) 0 := by
  obtain ⟨i, A, eA⟩ := hX
  obtain ⟨j, B, eB⟩ := hY
  refine ⟨i + j, (p : ℤ) ^ j • A + (p : ℤ) ^ i • B, ?_⟩
  rw [sub_zero] at eA eB ⊢
  simp only [w277309] at *
  ext a b
  have e1 := congrFun (congrFun eA a) b
  have e2 := congrFun (congrFun eB a) b
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul] at e1 e2 ⊢
  push_cast
  rw [pow_add]
  linear_combination (p : ℚ) ^ j * e1 + (p : ℚ) ^ i * e2

def w750479 {n : ℕ} (p : ℕ) (Y : w427199 n ℚ) : Prop := ∃ j : ℕ, ∃ Z : w427199 n ℤ, (p : ℚ) ^ j • Y = w277309 Z

theorem w687407 {n p M : ℕ} {X Y : w427199 n ℚ} (hX : Eqv p M X 0) (hY : w750479 p Y) :
    Eqv p M (Y * X) 0 ∧ Eqv p M (X * Y) 0 := by
  obtain ⟨i, A, eA⟩ := hX
  obtain ⟨j, Z, eZ⟩ := hY
  rw [sub_zero] at eA
  have hz : ∀ B C : w427199 n ℤ, w277309 (B * C) = w277309 B * w277309 C := fun B C => (Int.castRingHom ℚ).mapMatrix.map_mul B C
  refine ⟨⟨j + i, Z * A, ?_⟩, ⟨i + j, A * Z, ?_⟩⟩
  · calc (p : ℚ) ^ (j + i) • (Y * X - 0) = ((p : ℚ) ^ j • Y) * ((p : ℚ) ^ i • X) := by
          rw [sub_zero, smul_mul_smul_comm, pow_add]
      _ = w277309 Z * ((M : ℚ) • w277309 A) := by rw [eZ, eA]
      _ = (M : ℚ) • w277309 (Z * A) := by rw [hz, mul_smul_comm]
  · calc (p : ℚ) ^ (i + j) • (X * Y - 0) = ((p : ℚ) ^ i • X) * ((p : ℚ) ^ j • Y) := by
          rw [sub_zero, smul_mul_smul_comm, pow_add]
      _ = ((M : ℚ) • w277309 A) * w277309 Z := by rw [eA, eZ]
      _ = (M : ℚ) • w277309 (A * Z) := by rw [hz, smul_mul_assoc]


theorem w116448 {n : ℕ} (L : w148367 n) {R : Type} [CommRing R] (v w : w295602 n R) :
    ad L R (v + w) = ad L R v + ad L R w := by
  simp only [ad, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem w821637 {n : ℕ} (L : w148367 n) (b : w295602 n ℤ) : ad L ℚ (w684624 b) = w277309 (ad L ℤ b) := by
  ext i j
  simp only [ad, w684624, w277309, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    Int.cast_id]

theorem w446774 {n : ℕ} (U : w427199 n ℤ) (b : w295602 n ℤ) : w277309 U *ᵥ w684624 b = w684624 (U *ᵥ b) :=
  funext fun i => (RingHom.map_mulVec (Int.castRingHom ℚ) U b i).symm

theorem w969612 {n : ℕ} (B C : w427199 n ℤ) : w277309 (B * C) = w277309 B * w277309 C := (Int.castRingHom ℚ).mapMatrix.map_mul B C

theorem w254402 {n : ℕ} (a : w295602 n ℚ) : ∃ N : ℕ, 0 < N ∧ ∃ a' : w295602 n ℤ, w684624 a' = (N : ℚ) • a := by
  refine ⟨∏ i, (a i).den, Finset.prod_pos fun i _ => (a i).den_pos,
    fun i => (((∏ i, (a i).den) / (a i).den : ℕ) : ℤ) * (a i).num, funext fun i => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)
  simp only [w684624, Pi.smul_apply, smul_eq_mul]
  rw [hk, Nat.mul_div_cancel_left _ (a i).den_pos]
  push_cast
  rw [← Rat.mul_den_eq_num (a i)]
  ring

theorem w675438 {n p M : ℕ} {A B : w427199 n ℤ} (h : w217210 M A B) : Eqv p M (w277309 A - w277309 B) 0 := by
  choose c hc using fun i j => h i j
  refine ⟨0, Matrix.of c, ?_⟩
  ext i j
  have := hc i j
  simp only [Matrix.sub_apply] at this
  simp [w277309, Matrix.sub_apply]
  exact_mod_cast this

theorem w181410 {n p M : ℕ} {X : w427199 n ℚ} (h : Eqv p M X 0) : Eqv p M (-X) 0 := by
  obtain ⟨j, A, e⟩ := h
  refine ⟨j, -A, ?_⟩
  rw [sub_zero] at e ⊢
  rw [smul_neg, e]
  ext i k
  simp [w277309]

theorem w449491 {n p M : ℕ} {X Y : w427199 n ℚ} (hX : Eqv p M X 0) (hY : Eqv p M Y 0) : Eqv p M (X - Y) 0 := by
  rw [sub_eq_add_neg]; exact w275779 hX (w181410 hY)

theorem w985112 {n p : ℕ} (U : w427199 n ℤ) : w750479 p (w277309 U) := ⟨0, U, by rw [pow_zero, one_smul]⟩

theorem w583280 {n p : ℕ} {δ : w427199 n ℚ} {U : w427199 n ℤ} (h : Eqv p 1 δ (w277309 U)) : w750479 p δ := by
  obtain ⟨j, A, e⟩ := h
  refine ⟨j, A + Matrix.of fun i k => (p : ℤ) ^ j * U i k, ?_⟩
  rw [Nat.cast_one, one_smul, smul_sub, sub_eq_iff_eq_add] at e
  rw [e]
  ext i k
  simp [w277309]

theorem w044849 {n : ℕ} (L : w148367 n) {p M : ℕ} {E : w427199 n ℚ} (h : Eqv p M E 0) (b : w295602 n ℤ) :
    Eqv p M (ad L ℚ (E *ᵥ w684624 b)) 0 := by
  obtain ⟨j, A, e⟩ := h
  refine ⟨j, ad L ℤ (A *ᵥ b), ?_⟩
  rw [sub_zero] at e ⊢
  rw [← w903907, ← Matrix.smul_mulVec, e, Matrix.smul_mulVec, w903907, w446774, w821637]

theorem w000245 {n p : ℕ} (hp : p.Prime) (L : w148367 n) {δ : w427199 n ℚ} {u : ℕ → w427199 n ℤ}
    (he : ∀ M, 0 < M → M.Coprime p → Eqv p M δ (w277309 (u M)))
    (hu : ∀ M, 0 < M → ∀ a : w295602 n ℤ, w217210 M (u M * ad L ℤ a) (ad L ℤ (u M *ᵥ a) * u M)) :
    ∀ a, δ * ad L ℚ a = ad L ℚ (δ *ᵥ a) * δ := by
  have w084346 : w750479 p δ := w583280 (he 1 one_pos (Nat.coprime_one_left p))
  have hb : ∀ b : w295602 n ℤ, δ * ad L ℚ (w684624 b) - ad L ℚ (δ *ᵥ w684624 b) * δ = 0 := fun b => w408636 hp fun M M0 w335936 => by
    have hE : Eqv p M (δ - w277309 (u M)) 0 := by
      obtain ⟨j, A, e⟩ := he M M0 w335936; exact ⟨j, A, by rw [sub_zero]; exact e⟩
    have split : ad L ℚ (δ *ᵥ w684624 b) = ad L ℚ ((δ - w277309 (u M)) *ᵥ w684624 b) + ad L ℚ (w277309 (u M) *ᵥ w684624 b) := by
      rw [← w116448, sub_mulVec, sub_add_cancel]
    have key : δ * ad L ℚ (w684624 b) - ad L ℚ (δ *ᵥ w684624 b) * δ =
        (w277309 (u M) * ad L ℚ (w684624 b) - ad L ℚ (w277309 (u M) *ᵥ w684624 b) * w277309 (u M)) + (δ - w277309 (u M)) * ad L ℚ (w684624 b)
          - ad L ℚ (w277309 (u M) *ᵥ w684624 b) * (δ - w277309 (u M)) - ad L ℚ ((δ - w277309 (u M)) *ᵥ w684624 b) * δ := by
      rw [split]; noncomm_ring
    rw [key]
    have t1 : Eqv p M (w277309 (u M) * ad L ℚ (w684624 b) - ad L ℚ (w277309 (u M) *ᵥ w684624 b) * w277309 (u M)) 0 := by
      rw [w821637, w446774, w821637, ← w969612, ← w969612]
      exact w675438 (hu M M0 b)
    refine w449491 (w449491 (w275779 t1 (w687407 hE ?_).2) (w687407 hE ?_).1)
      (w687407 (w044849 L hE b) w084346).2
    · rw [w821637]; exact w985112 _
    · rw [w446774, w821637]; exact w985112 _
  intro a
  obtain ⟨N, w314287, a', ha'⟩ := w254402 a
  have := hb a'
  rw [ha', w903907, mulVec_smul, w903907, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_eq_zero] at this
  exact sub_eq_zero.1 (this.resolve_left (Nat.cast_ne_zero.2 w314287.ne'))

theorem w543434 {n p : ℕ} (hp : p.Prime) {δ : w427199 n ℚ} {u : ℕ → w427199 n ℤ}
    (he : ∀ M, 0 < M → M.Coprime p → Eqv p M δ (w277309 (u M))) (b : w295602 n ℤ)
    (hu : ∀ (M : ℕ) i, 0 < M → (M : ℤ) ∣ (u M *ᵥ b - b) i) : δ *ᵥ w684624 b = w684624 b := by
  funext i
  refine sub_eq_zero.1 (w235968 hp fun M M0 w335936 => ?_)
  obtain ⟨j, A, e⟩ := he M M0 w335936
  obtain ⟨w, hw⟩ := hu M i M0
  refine ⟨j, (A *ᵥ b) i + (p : ℤ) ^ j * w, ?_⟩
  have e2 := congrFun (congrArg (· *ᵥ w684624 b) e) i
  simp only [Matrix.smul_mulVec, sub_mulVec, w446774, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e2
  have hw' : ((u M *ᵥ b) i : ℚ) - b i = M * w := by exact_mod_cast hw
  simp only [w684624] at e2 hw' ⊢
  push_cast
  linear_combination e2 + (p : ℚ) ^ j * hw'


theorem w842733 (D : w063846) {𝔱 : w508236 D.n} {x : w295602 D.n ℝ} (h : w871026 D 𝔱 x) {t : w295602 D.n ℚ} (ht : t ∈ 𝔱) :
    ad D.L ℝ x *ᵥ w729349 t = 0 := by
  let f : w295602 D.n ℝ →ₗ[ℝ] w295602 D.n ℝ :=
    { toFun := fun y => ad D.L ℝ y *ᵥ w729349 t
      map_add' := fun y y' => by simp only [w116448, add_mulVec]
      map_smul' := fun r y => by simp only [w903907, Matrix.smul_mulVec, RingHom.id_apply] }
  have hq : ∀ s : w295602 D.n ℚ, ad D.L ℝ (w729349 s) = (ad D.L ℚ s).map (Rat.cast : ℚ → ℝ) := fun s => by
    ext i j; simp [ad, w729349, Matrix.sum_apply]
  have : Submodule.span ℝ (w729349 '' (𝔱 : Set (w295602 D.n ℚ))) ≤ LinearMap.ker f := Submodule.span_le.2 (by
    rintro _ ⟨s, hs, rfl⟩
    show ad D.L ℝ (w729349 s) *ᵥ w729349 t = 0
    rw [hq]
    funext i
    exact (RingHom.map_mulVec (Rat.castHom ℝ) (ad D.L ℚ s) t i).symm.trans (by rw [(h.2 t).1 ht s hs]; simp))
  exact this h.1.2.2

theorem w533793 (D : w063846) {x : w295602 D.n ℝ} (hx : x ∈ D.X) : ad D.L ℂ (v337716 x) ^ 3 = -ad D.L ℂ (v337716 x) := by
  have h := (connectedComponentIn_subset _ _ hx).1
  rw [w154816, show (ad D.L ℝ x).map Complex.ofReal = Complex.ofRealHom.mapMatrix (ad D.L ℝ x) from rfl, ← map_pow, h,
    map_neg]

def w416067 (s : ℂ) : ℤ := if s = 1 then 1 else if s = -1 then -1 else 0

theorem w923625 (k : ℤ) (hk : |k| ≤ 1) : w416067 (k : ℂ) = k ∧ w416067 (-(k : ℂ)) = -k := by
  have := abs_le.1 hk
  have : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl | rfl <;> norm_num [w416067]

theorem w053783 (s : ℂ) : |w416067 s| ≤ 1 := by
  unfold w416067; split_ifs <;> norm_num

theorem w354034 {t : ℂ} (h : t ^ 3 = -t) : ∃ k : ℤ, |k| ≤ 1 ∧ (k : ℂ) = Complex.I * t ∧ starRingEnd ℂ t = -t := by
  have : t * (t - Complex.I) * (t + Complex.I) = 0 := by linear_combination h - t * Complex.I_sq
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact ⟨0, by norm_num, by simp [h2], by simp [h2]⟩
    · rw [sub_eq_zero.1 h2]; exact ⟨-1, by norm_num, by simp, by simp⟩
  · rw [eq_neg_of_add_eq_zero_left h1]; exact ⟨1, by norm_num, by simp, by simp⟩

theorem w414288 {m : ℕ} {A : w427199 m ℂ} (hA : A.map (starRingEnd ℂ) = A) {z : w295602 m ℂ} {b : ℂ} (h : A *ᵥ z = b • z) :
    A *ᵥ (fun i => starRingEnd ℂ (z i)) = starRingEnd ℂ b • (fun i => starRingEnd ℂ (z i)) := by
  funext i
  have := RingHom.map_mulVec (starRingEnd ℂ) A z i
  rw [hA, h] at this
  exact this.symm.trans (by simp)

theorem w386193 {m : ℕ} (δ : w427199 m ℚ) : (w933418.v083616 δ).map (starRingEnd ℂ) = w933418.v083616 δ := by
  ext i j; simp [w933418.v083616]

theorem w482383 (D : w063846) (x : w295602 D.n ℝ) : (ad D.L ℂ (v337716 x)).map (starRingEnd ℂ) = ad D.L ℂ (v337716 x) := by
  rw [w154816]; ext i j; simp

theorem w672471 {b : ℂ} (h : ‖b‖ = 1) : b⁻¹ = starRingEnd ℂ b := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]; simp

theorem w396069 (D : w063846) {x : w295602 D.n ℝ} (hx : x ∈ D.X) {δ₀ : w427199 D.n ℚ} {w719490 : ℂ[X]}
    (hP : D.w046811 x = aeval (w933418.v083616 δ₀) w719490) {z : w295602 D.n ℂ} {b : ℂ} (hz : z ≠ 0) (h : w933418.v083616 δ₀ *ᵥ z = b • z) :
    ad D.L ℂ (Complex.I • v337716 x) *ᵥ z = (w416067 (Complex.I * eval b w719490) : ℂ) • z ∧
      w416067 (Complex.I * eval (starRingEnd ℂ b) w719490) = -w416067 (Complex.I * eval b w719490) := by
  have ev : ∀ {w : w295602 D.n ℂ} {c : ℂ}, w933418.v083616 δ₀ *ᵥ w = c • w → ad D.L ℂ (v337716 x) *ᵥ w = eval c w719490 • w := fun {w c} hw => by
    have := w510956 (K := ℂ) hw w719490
    rw [← hP, coe_aeval_eq_eval] at this
    exact this
  have e1 := ev h
  have w694113 : (eval b w719490) ^ 3 = -eval b w719490 := by
    have := w510956 (K := ℂ) e1 (Polynomial.X ^ 3)
    simp only [map_pow, aeval_X, w533793 D hx, neg_mulVec, e1] at this
    exact smul_left_injective ℂ hz (this.symm.trans (neg_smul _ _).symm)
  obtain ⟨k, hk, w666504, hc⟩ := w354034 w694113
  have w965372 : (fun i => starRingEnd ℂ (z i)) ≠ 0 := fun e => hz (funext fun i => by simpa using congrFun e i)
  have w033666 := ev (w414288 (w386193 δ₀) h)
  have w574061 := w414288 (w482383 D x) e1
  have w727708 : eval (starRingEnd ℂ b) w719490 = -eval b w719490 := by
    rw [← hc]; exact smul_left_injective ℂ w965372 (w033666.symm.trans w574061)
  refine ⟨?_, ?_⟩
  · rw [w903907, Matrix.smul_mulVec, e1, smul_smul, ← w666504, (w923625 k hk).1]
  · rw [w727708, mul_neg, ← w666504, (w923625 k hk).1, (w923625 k hk).2]


theorem w788887 {m : ℕ} {δ₀ ψ : w427199 m ℚ} {P : ℚ[X]} (hψ : ψ = aeval δ₀ P) {z : w295602 m ℂ} {b : ℂ} (hz : z ≠ 0)
    (h : w933418.v083616 δ₀ *ᵥ z = b • z) : w933418.v083616 ψ *ᵥ z = aeval b P • z ∧ aeval b P ∈ w022064 ψ := by
  have e1 : w933418.v083616 ψ *ᵥ z = aeval b P • z := by rw [hψ, w569306]; exact w510956 h P
  refine ⟨e1, mem_rootSet.2 ⟨minpoly.ne_zero (Matrix.isIntegral ψ), ?_⟩⟩
  have e2 := w510956 e1 (minpoly ℚ ψ)
  rw [← w569306, minpoly.aeval, show w933418.v083616 (0 : w427199 m ℚ) = 0 from Matrix.map_zero _ Rat.cast_zero, zero_mulVec] at e2
  by_contra ne
  exact hz (smul_right_injective _ ne (e2.symm.trans (smul_zero _).symm))

theorem w345573 : w429750 := by
  classical
  intro _ w748634 w057319 sep w332982 fin good w878428 S ord D w996693
  obtain ⟨k, w334231, w472461⟩ := ord D w996693
  haveI := w334231
  obtain ⟨w990750, w819094, w624311⟩ := w012059 k
  refine ⟨w990750 * D.n.factorial, (S.C D).ζ 3, mul_pos w819094 (Nat.factorial_pos _), ((S.C D).base 3 (by norm_num) dvd_rfl).2,
    fun p v x 𝔱 f u _ hζ cf w382937 w062960 => ?_⟩
  have hp : p.Prime := v.hp.1
  obtain ⟨w349351, hIn, hkx⟩ := (good D (S.C D)).2 x (w031033 D w382937)
  haveI : FiniteDimensional ℚ w349351 := hIn.2.1
  have w042865 := (S.C D).wf _ x x u w062960
  rcases Nat.eq_zero_or_pos f with rfl | w085608
  · refine ⟨1, ⟨⟨fun a => by rw [one_mul, one_mulVec, mul_one], fun y hy => by
      rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]; exact hy⟩, by simp, fun a _ => one_mulVec a⟩,
      by rw [pow_zero, one_smul]; exact isIntegral_one, fun M hM => ?_⟩
    have m1 : (S.C D).w180751 (RingEquiv.refl ℂ) x x fun _ => 1 :=
      ((S.C D).one x w382937.1.1 x _).2 ⟨1, Subgroup.one_mem _, by simp [v089970], fun N _ i j => by simp⟩
    have w342583 : (S.C D).w180751 (RingEquiv.refl ℂ) x x u := by rw [pow_zero] at w062960; exact w062960
    obtain ⟨hf1, -⟩ := fin D (S.C D) w349351 x hIn M hM.1
    have cg := hf1 _ _ _ m1 w342583
    obtain ⟨j, A, e⟩ := w675438 (p := p) cg
    exact ⟨j, A, by rw [sub_zero] at e; rw [← e, show w277309 (1 : w427199 D.n ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]⟩
  set τ := v.σ ^ f
  obtain ⟨δ₀, hsep, w724196, w719490, hPc⟩ := sep D 𝔱 x w382937
  obtain ⟨N, w314287, hN⟩ := w472461 𝔱 x δ₀ w382937 hsep
  obtain ⟨-, -, w510773, -⟩ := w332982 D x w382937.1.1 δ₀ hsep.1.1.1 hsep.1.2.1 (w225082 D w382937.1.2.2 hsep.1.2.2)
  haveI : Finite (w022064 δ₀) := (rootSet_finite _ _).to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (w022064 δ₀)) :=
    IntermediateField.finiteDimensional_adjoin fun b hb =>
      (show IsAlgebraic ℚ b from ⟨_, (mem_rootSet.1 hb).1, (mem_rootSet.1 hb).2⟩).isIntegral
  set k' : w559729 := k ⊔ IntermediateField.adjoin ℚ (w022064 δ₀) ⊔ w349351
  have w119817 : τ ((S.C D).ζ 3) = (S.C D).ζ 3 := pow_mem (S := MulAction.stabilizer w509195 ((S.C D).ζ 3)) hζ f
  have w825776 : v050344 k' τ := by
    obtain ⟨s, hs⟩ := (Dvd.intro _ rfl : w990750 ∣ w990750 * D.n.factorial).trans cf
    obtain ⟨s', hs'⟩ := (Dvd.intro_left _ rfl : D.n.factorial ∣ w990750 * D.n.factorial).trans cf
    have h1 : v050344 k τ := by
      show v050344 k (v.σ ^ f); rw [hs, pow_mul]; exact (v817048 k).pow_mem (w624311 v.σ) s
    have h2 : v050344 (IntermediateField.adjoin ℚ (w022064 δ₀)) τ := by
      show v050344 _ (v.σ ^ f); rw [hs', pow_mul]; exact (v817048 _).pow_mem (w778043 δ₀ v.σ) s'
    exact w774274.2 (sup_le (sup_le (w774274.1 h1) (w774274.1 h2)) (w774274.1 (hkx τ u w119817 w062960)))
  let mk : w509195 → ℕ → w427199 D.n ℤ := fun σ => if σ = τ then u else if h : ∃ w, (S.C D).w180751 σ x x w then h.choose else 1
  have w815365 : ∀ σ, v050344 k' σ → (S.C D).w180751 σ x x (mk σ) := fun σ hσ => by
    by_cases e : σ = τ
    · simp only [mk, if_pos e]; rw [e]; exact w062960
    · have ex := (w748634 D (S.C D) w349351 x hIn).2.1 σ fun a m => hσ a (le_sup_right (a := k ⊔ _) m)
      simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
  have w399803 : ∀ σ, (S.C D).w180751 σ x x (mk σ) ∨ mk σ = 1 := fun σ => by
    by_cases e : σ = τ
    · left; simp only [mk, if_pos e]; rw [e]; exact w062960
    · by_cases ex : ∃ w, (S.C D).w180751 σ x x w
      · left; simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
      · right; simp only [mk, if_neg e, dif_neg ex]
  have w182588 : mk τ = u := if_pos rfl
  let wt : ℂ → ℤ := fun b => w416067 (Complex.I * eval b w719490)
  obtain ⟨P, hPb, hPe⟩ := w878428 D.n N δ₀ wt k' mk w314287 hsep.2.2.1 inferInstance
    (fun b hb => ⟨(le_sup_left : k ⊔ IntermediateField.adjoin ℚ (w022064 δ₀) ≤ k') ((le_sup_right : IntermediateField.adjoin ℚ (w022064 δ₀) ≤ k ⊔ IntermediateField.adjoin ℚ (w022064 δ₀))
        (IntermediateField.subset_adjoin ℚ (w022064 δ₀) hb)), w510773 b hb, w053783 _, by
      obtain ⟨z, hz, hzb⟩ := w945018 δ₀ hb
      show w416067 (Complex.I * eval b⁻¹ w719490) = -w416067 (Complex.I * eval b w719490)
      rw [w672471 (w510773 b hb)]; exact (w396069 D w382937.1.1 hPc hz hzb).2⟩)
    (fun M hM => by
      obtain ⟨hf1, E, w123312, hE⟩ := fin D (S.C D) w349351 x hIn M hM
      refine ⟨fun σ σ' hσ hσ' => hf1 _ _ _ (w815365 _ ((v817048 k').mul_mem hσ hσ'))
          ((S.C D).mul σ' σ x x x _ _ (w815365 σ' hσ') (w815365 σ hσ)), fun σ M' hσ hd =>
          ((S.C D).wf _ x x _ (w815365 σ hσ)).2.2.2.1 M' M hM hd, E, w123312, fun σ hσ => ?_⟩
      rcases w399803 σ with hm | e
      · exact hE σ _ hσ hm
      · rw [e]; intro i j; simp)
    (fun q w hq hw => by
      have hfw : v050344 k' w.σ := hw.v062926
      obtain ⟨ψ, hψ, w313463, hψs⟩ := hN q w (mk w.σ) hq (hw.mono le_sup_left) (w815365 _ hfw)
      obtain ⟨P', hP'⟩ := w724196 ψ hψ
      obtain ⟨-, -, w873024, -⟩ := w332982 D x w382937.1.1 ψ hψ.1.1 hψ.2.1 (w225082 D w382937.1.2.2 hψ.2.2)
      refine ⟨P', fun b hb => ?_, fun M hM hc => hP' ▸ w313463 M hM hc⟩
      obtain ⟨z, hz, hzb⟩ := w945018 δ₀ hb
      obtain ⟨e1, e2⟩ := w788887 hP' hz hzb
      exact ⟨w873024 _ e2, hψs z _ _ hz (w396069 D w382937.1.1 hPc hz hzb).1 e1⟩)
    p f v τ w825776 (w710322 v w085608)
  rw [w182588] at hPe
  have hom := w000245 hp D.L hPe fun M M0 a => (w042865.2.2.2.2 M M0 a).1
  have det := w220877 δ₀ hsep.2.2.1 P fun b hb h0 => by
    have := (hPb b hb).1; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hfix : ∀ a ∈ 𝔱, aeval δ₀ P *ᵥ a = a := fun a ha => by
    obtain ⟨N', w018519, a', ha'⟩ := w254402 a
    have mt : w684624 a' ∈ 𝔱 := by rw [ha']; exact 𝔱.smul_mem _ ha
    have := w543434 hp hPe a' fun M i M0 => w057319 D (S.C D) τ x u w062960 a' (w842733 D w382937 mt) M i M0
    rw [ha', mulVec_smul] at this
    exact smul_right_injective _ (Nat.cast_ne_zero.2 w018519.ne') this
  obtain ⟨iso, -⟩ := w332982 D x w382937.1.1 _ hom det (w225082 D w382937.1.2.2 hfix)
  refine ⟨aeval δ₀ P, ⟨iso.2.2, det, hfix⟩, ?_, fun M hM => hPe M hM.1 hM.2.2⟩
  have e : (p : ℚ) ^ f • aeval δ₀ P = aeval δ₀ (C ((p : ℚ) ^ f) * P) := by
    rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [e]
  refine w546051 δ₀ hsep.2.2.1 _ fun b hb => ?_
  rw [map_mul, aeval_C]
  convert (hPb b hb).2 using 2
  simp

end w581521.w851932

module
public import P.M57329
public import P.M34476

@[expose] public section

namespace w439130.w966260.w930355.v633830
open MvPolynomial IntermediateField

def w774553 (b : ℕ) : ℕ := b + b * (b + 1)

def w227166 (b : ℕ) : ℕ := w774553 b + b * w774553 b + 1

def w249736 (b : ℕ) : ℕ := (b * b + 1) * w227166 b + (b * b + 1) + 1

def w074487 (b : ℕ) : ℕ := w774553 b * b + b + w227166 b

def w888053 (b : ℕ) : ℕ :=
  b * (b * b * (w074487 b + w249736 b) + b * b) + 3 * b + (w774553 b * b + b)

theorem w478988 (b : ℕ) : w774553 b ≤ w227166 b :=
  (Nat.le_add_right (w774553 b) (b * w774553 b)).trans (Nat.le_succ _)

theorem w314731 {X : ℕ} (hX : 2 ≤ X) : ∀ b : ℕ, b + 1 ≤ X ^ b
  | 0 => by simp
  | b + 1 => by
    have := w314731 hX b
    rw [pow_succ]; nlinarith

theorem w944928 {X b e : ℕ} {x y : ℤ} (hX : 2 ≤ X) (he : e ≤ b) (hx : x.natAbs ≤ X ^ b)
    (hy : y.natAbs ≤ X ^ b) : (x - e * y).natAbs ≤ X ^ (2 * b) := by
  have h1 : (x - e * y).natAbs ≤ x.natAbs + e * y.natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_sub_le x (e * y)
  have h2 := Nat.mul_le_mul_right (X ^ b) (w314731 hX b)
  have h3 := Nat.mul_le_mul he hy
  rw [two_mul, pow_add]
  nlinarith

theorem w754566 {X b s : ℕ} {x : ℤ} {e : Fin s → ℕ} {y : Fin s → ℤ} (hX : 2 ≤ X) (hs : s ≤ b)
    (he : ∀ i, e i ≤ b) (hx : x.natAbs ≤ X ^ b) (hy : ∀ i, (y i).natAbs ≤ X ^ b) :
    (x + ∑ i, (e i : ℤ) * y i).natAbs ≤ X ^ (3 * b) := by
  have hy' : ∀ i, |y i| ≤ (X : ℤ) ^ b := fun i => by have := hy i; zify at this; exact this
  have hx' : |x| ≤ (X : ℤ) ^ b := by zify at hx; exact hx
  have hP : (b : ℤ) + 1 ≤ (X : ℤ) ^ b := by exact_mod_cast w314731 hX b
  have hs' : (s : ℤ) ≤ b := by exact_mod_cast hs
  have hP0 : (0 : ℤ) ≤ (X : ℤ) ^ b := by positivity
  have hsum : |∑ i, (e i : ℤ) * y i| ≤ s * (b * (X : ℤ) ^ b) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ Finset.univ, |(e i : ℤ) * y i| ≤ b * (X : ℤ) ^ b := fun i _ => by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul (by exact_mod_cast he i) (hy' i) (abs_nonneg _) (by positivity)
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp
  zify
  have h3 : (X : ℤ) ^ (3 * b) = (X : ℤ) ^ b * (X : ℤ) ^ b * (X : ℤ) ^ b := by
    rw [show 3 * b = b + b + b by ring, pow_add, pow_add]
  rw [h3]
  have hsq : 1 + (b : ℤ) * b ≤ (X : ℤ) ^ b * (X : ℤ) ^ b := by nlinarith
  have w718680 : (s : ℤ) * (b * (X : ℤ) ^ b) ≤ b * (b * (X : ℤ) ^ b) :=
    mul_le_mul_of_nonneg_right hs' (by positivity)
  calc |x + ∑ i, (e i : ℤ) * y i| ≤ |x| + |∑ i, (e i : ℤ) * y i| := abs_add_le _ _
    _ ≤ (X : ℤ) ^ b + b * (b * (X : ℤ) ^ b) := add_le_add hx' (hsum.trans w718680)
    _ = (1 + (b : ℤ) * b) * (X : ℤ) ^ b := by ring
    _ ≤ (X : ℤ) ^ b * (X : ℤ) ^ b * (X : ℤ) ^ b := mul_le_mul_of_nonneg_right hsq hP0

theorem w581320 {X B m b' : ℕ} {h c : ℤ} (hX : 2 ≤ X) (hh : h.natAbs ≤ X ^ B)
    (hc : c.natAbs ≤ X ^ b') (hm : m ≤ b') : (h ^ m * c).natAbs ≤ X ^ (B * b' + b') := by
  rw [Int.natAbs_mul, Int.natAbs_pow, pow_add]
  refine Nat.mul_le_mul ((Nat.pow_le_pow_left hh m).trans ?_) hc
  rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hm)

theorem w258743 {R : Type} [CommRing R] (p : Polynomial R) :
    (Polynomial.integralNormalization p).natDegree ≤ p.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
  rw [Polynomial.integralNormalization_coeff, ite_eq_right, Polynomial.coeff_eq_zero_of_natDegree_lt hN, zero_mul]
  intro h
  have := Polynomial.natDegree_eq_of_degree_eq_some h
  omega

theorem w849074 {R : Type} [CommRing R] (n : ℕ) (z : ℕ → R) (j : ℕ) :
    (Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k).coeff j =
      if j = n then 1 else if j < n then z j else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases h1 : j = n <;> by_cases h2 : j < n <;> first | omega | simp [h1, h2, Finset.mem_range]

theorem w663764 {s : ℕ} (χ : w658516 s →+* ℂ) (t' : Fin s → ℚ)
    (hχ : χ.comp v671116 = (algebraMap ℚ ℂ).comp (aeval t').toRingHom) (y : w658516 s) (v : ℚ)
    (hy : χ y = algebraMap ℚ ℂ v) : (minpoly (w222586 s) y).eval₂ (aeval t').toRingHom v = 0 := by
  apply (algebraMap ℚ ℂ).injective
  rw [map_zero, Polynomial.hom_eval₂, ← hχ, ← hy, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
    minpoly.aeval, map_zero]

theorem w785689 (hSC : w689631) (w928473 : w287648) (w095606 : w997316) (w921091 : w075802)
    (w333706 : w567295) (w534046 : w999631) {G : ℕ → ℕ} (hG : ∀ b, w888053 b ≤ G b) {X b s r d : ℕ}
    {a : Fin d → ℚ} (S : v750023 X b (s + 1) r a) (hd : s + 1 + r = d) (hX : 2 ≤ X) (hdb : d ≤ b)
    (hrel : w739731 X b S.v812463) : Nonempty (v750023 X (G b) s (r + 1) a) := by
  obtain ⟨H, w152520, hHs, w757326⟩ := hrel
  have hb : 1 ≤ b := by omega
  have w718680 : s + 1 ≤ b := by omega
  have hX1 : 1 ≤ X := by omega
  have w075897 := hG b
  have w233372 : 3 * b ≤ G b := ((Nat.le_add_left (3 * b) _).trans (Nat.le_add_right _ _)).trans w075897
  have w272413 : w774553 b * b + b ≤ G b := (Nat.le_add_left _ _).trans w075897
  have hbound : ∀ β, β ≤ w074487 b + w249736 b → (s + 1) * (b * b * β + b * b) ≤ G b := fun β hβ =>
    (Nat.mul_le_mul w718680 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hβ) _)).trans
      (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans w075897)
  obtain ⟨e, h₀, he, hh₀, hlc⟩ := w616809 H w152520
  have w681963 : ∀ i, e i ≤ b := fun i => (he i).trans hHs.1
  obtain ⟨w356485, w268985⟩ := w485583 hSC e H hX w681963 hHs
  have w447081 := w850528 e H S.v812463
  rw [w757326] at w447081
  set t' : Fin s → ℚ := fun i => S.v812463 i.succ - e i * S.v812463 0 with ht'
  have w222645 : h₀.natAbs ≤ X ^ w774553 b := by
    have h := w356485.2 (w381272 e H).natDegree
    rw [Polynomial.coeff_natDegree, hlc] at h
    exact w176629 h
  have hD : 1 ≤ (w381272 e H).natDegree := by
    by_contra h0
    have w918091 : (w381272 e H).natDegree = 0 := by omega
    have hc0 : (w381272 e H).coeff 0 = C h₀ := by rw [← w918091, Polynomial.coeff_natDegree, hlc]
    rw [Polynomial.eq_C_of_natDegree_eq_zero w918091, hc0, Polynomial.eval₂_C] at w447081
    simp at w447081
    exact hh₀ w447081
  obtain ⟨χ, w859772⟩ := w095606 s fun i => algebraMap ℚ ℂ (t' i)
  have hχ : χ.comp v671116 = (algebraMap ℚ ℂ).comp (aeval t').toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int ((χ.comp v671116).comp C)
        (((algebraMap ℚ ℂ).comp (aeval t').toRingHom).comp C)) c
    · simp [w859772]
  have w325582 : ∀ P : w222586 s, χ (v671116 P) = algebraMap ℚ ℂ (aeval t' P) := fun P => RingHom.congr_fun hχ P
  have w430986 : ∀ c : ℤ, χ (v671116 (C c)) = (c : ℂ) := fun c => by rw [w325582]; simp
  have w555552 : w381272 e H ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hD; omega
  have hqm : ((Polynomial.integralNormalization (w381272 e H)).map v671116).Monic :=
    (Polynomial.monic_integralNormalization w555552).map _
  have w607483 : (χ.comp v671116) (w381272 e H).leadingCoeff = (h₀ : ℂ) := by rw [hlc, RingHom.comp_apply, w430986]
  have w432456 : (((Polynomial.integralNormalization (w381272 e H)).map v671116).map χ).IsRoot
      ((h₀ : ℂ) * algebraMap ℚ ℂ (S.v812463 0)) := by
    rw [Polynomial.IsRoot.def, Polynomial.map_map, Polynomial.eval_map, ← w607483,
      Polynomial.integralNormalization_eval₂_leadingCoeff_mul hD, hχ, ← Polynomial.hom_eval₂, w447081, map_zero,
      mul_zero]
  obtain ⟨τ, w411205, w103126⟩ := w333706 s _ χ _ hqm w432456
  have w157987 : v489348 X (w227166 b) τ := by
    refine w921091 X (w774553 b + b * w774553 b) s _ τ hX hqm (fun j => ?_) w411205
    rw [Polynomial.coeff_map, Polynomial.integralNormalization_coeff]
    split_ifs
    · rw [map_one]; exact w622312 w928473 hX (w127020 w928473 hX) (Nat.zero_le _)
    · rw [hlc, map_mul, map_pow]
      refine w622312 w928473 hX (w266276 w928473 hX (w589864 w928473 hX (w356485.2 j))
        (v246557 w928473 hX (w589864 w928473 hX (w677033 (σ := Fin s) w222645)) _)) ?_
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have w577688 : (((Polynomial.integralNormalization (w381272 e H)).map v671116).map (w658516 s).val.toRingHom).natDegree
      ≤ b := le_trans (by apply Polynomial.natDegree_map_le) (le_trans (by apply Polynomial.natDegree_map_le)
        ((w258743 _).trans w268985))
  have w107972 : ∀ y : w658516 s, (w658516 s).val.toRingHom y = (y : w384117 s) := fun _ => rfl
  obtain ⟨w305217, -, w355395, w440553, w430404⟩ := w542973 (⊥ : IntermediateField (w932981 s) (w384117 s)) b
    (τ : w384117 s) _ (hqm.map _) w577688
    (fun j => by
      rw [Polynomial.coeff_map, Polynomial.coeff_map, w107972, w121366]
      exact IntermediateField.algebraMap_mem _ _)
    (Polynomial.IsRoot.map w411205)
  rw [IntermediateField.finrank_bot, one_mul] at w430404
  have w069190 : v489348 X (w074487 b) (v671116 (C (h₀ ^ (b - 1) * S.scale)) * τ) :=
    w266276 w928473 hX (w589864 w928473 hX (w677033 (w581320 hX w222645 S.w087159.2 (by omega)))) w157987
  have w041525 : ((v671116 (C (h₀ ^ (b - 1) * S.scale)) * τ : w658516 s) : w384117 s) ∈ w305217 := by
    have hc : ((v671116 (C (h₀ ^ (b - 1) * S.scale)) : w658516 s) : w384117 s) ∈ w305217 := by
      rw [w121366]; exact IntermediateField.algebraMap_mem _ _
    rw [MulMemClass.coe_mul]; exact mul_mem hc w355395
  have w462571 : (h₀ : ℂ) ^ b = (h₀ : ℂ) ^ (b - 1) * h₀ := by rw [← pow_succ, Nat.sub_add_cancel hb]
  have w490920 : χ (v671116 (C (h₀ ^ (b - 1) * S.scale)) * τ) =
      algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * S.v812463 0) := by
    rw [map_mul, w430986, w103126, map_mul, map_mul, map_pow, map_intCast, map_intCast, w462571]
    push_cast; ring
  have w365541 : ∀ j : Fin r, ∃ y : w658516 s, v489348 X (w249736 b) y ∧
      (∃ E : IntermediateField (w932981 s) (w384117 s), (y : w384117 s) ∈ E ∧ FiniteDimensional (w932981 s) E ∧
        Module.finrank (w932981 s) E ≤ b * b) ∧
      χ y = algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l) := by
    intro j
    obtain ⟨w426712, hMs, w262441⟩ := S.w211844 j
    generalize S.eqn j = M at w426712 hMs w262441
    generalize ∑ l, (S.left (Sum.inr j) l : ℚ) * a l = u at w262441 ⊢
    have w194921 : M.eval₂ (aeval S.v812463).toRingHom (S.scale * u) = 0 := w262441
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, w426712.coeff_natDegree, map_one, one_mul] at w194921
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at w194921
    have hz : ∀ k : ℕ, ∃ z : w658516 s,
        v489348 X ((b * (M.natDegree - k) + 1) * w227166 b + (b * (M.natDegree - k) + 1)) z ∧
        (z : w384117 s) ∈ (w932981 s)⟮(τ : w384117 s)⟯ ∧
        ∀ (χ' : w658516 s →+* ℂ) (c : ℂ), χ' τ = h₀ * c →
          χ' z = h₀ ^ (b * (M.natDegree - k)) * (w381272 e (M.coeff k)).eval₂ (χ'.comp v671116) c := by
      intro k
      obtain ⟨w569101, w814094⟩ := w485583 hSC e (M.coeff k) hX w681963 (hMs.2 k)
      refine w078960 w928473 hX _ (w569101.mono hX1 le_rfl (w478988 b)) ?_ h₀
        (w222645.trans (Nat.pow_le_pow_right hX1 (w478988 b))) τ w157987
      rcases lt_or_ge k M.natDegree with hk | hk
      · exact w814094.trans (Nat.le_mul_of_pos_right b (by omega))
      · rcases eq_or_lt_of_le hk with hk' | hk'
        · rw [← hk', w426712.coeff_natDegree]; simp [w381272]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk']; simp [w381272]
    choose z w787437 w769612 w237796 using hz
    have hnb : M.natDegree ≤ b := hMs.1
    generalize M.natDegree = n at w194921 w787437 w237796 hnb
    have w605015 : ∀ k, χ (z k) = algebraMap ℚ ℂ ((h₀ : ℚ) ^ (b * (n - k)) * aeval S.v812463 (M.coeff k)) := by
      intro k
      rw [w237796 k χ _ w103126, hχ, ← Polynomial.hom_eval₂, ht', w850528, map_mul, map_pow, map_intCast]
    have key : ((h₀ : ℚ) ^ b * S.scale * u) ^ n + ∑ k ∈ Finset.range n,
        (h₀ : ℚ) ^ (b * (n - k)) * aeval S.v812463 (M.coeff k) * ((h₀ : ℚ) ^ b * S.scale * u) ^ k = 0 := by
      have e1 : ∀ k ∈ Finset.range n, (h₀ : ℚ) ^ (b * (n - k)) * aeval S.v812463 (M.coeff k) *
          ((h₀ : ℚ) ^ b * S.scale * u) ^ k = (h₀ : ℚ) ^ (b * n) * (aeval S.v812463 (M.coeff k) * (S.scale * u) ^ k) := by
        intro k hk
        have hk' : k ≤ n := (Finset.mem_range.mp hk).le
        have : (h₀ : ℚ) ^ (b * n) = (h₀ : ℚ) ^ (b * (n - k)) * (h₀ : ℚ) ^ (b * k) := by
          rw [← pow_add, ← mul_add, Nat.sub_add_cancel hk']
        rw [this]; ring
      have h2 : ((h₀ : ℚ) ^ b * S.scale * u) ^ n = (h₀ : ℚ) ^ (b * n) * (S.scale * u) ^ n := by ring
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, h2, ← mul_add, add_comm, w194921, mul_zero]
    set Q : Polynomial (w658516 s) := Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k
      with hQ
    have w894379 : ∀ j, Q.coeff j = if j = n then 1 else if j < n then z j else 0 := w849074 n z
    have w382668 : Q.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
      rw [w894379, ite_eq_right (by omega), ite_eq_right (by omega)]
    have w544475 : Q.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one n w382668 (by rw [w894379, ite_eq_left rfl])
    have w513898 : (Q.map χ).IsRoot (algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * u)) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, hQ]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, w605015]
      rw [← map_zero (algebraMap ℚ ℂ), ← key]
      simp only [map_add, map_sum, map_mul, map_pow]
    obtain ⟨y, w378683, w047063⟩ := w333706 s Q χ _ w544475 w513898
    refine ⟨y, ?_, ?_, w047063⟩
    · refine w921091 X ((b * b + 1) * w227166 b + (b * b + 1)) s Q y hX w544475 (fun k => ?_) w378683
      rw [w894379]
      split_ifs with h1 h2
      · exact w622312 w928473 hX (w127020 w928473 hX) (Nat.zero_le _)
      · have hm : b * (n - k) ≤ b * b := Nat.mul_le_mul_left b (by omega)
        exact w622312 w928473 hX (w787437 k)
          (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ hm)) (Nat.succ_le_succ hm))
      · exact w403454 w928473 hX _
    · have hle : (w932981 s)⟮(τ : w384117 s)⟯ ≤ w305217 := IntermediateField.adjoin_simple_le_iff.mpr w355395
      obtain ⟨E, -, w716559, w865201, hE⟩ := w542973 w305217 n (y : w384117 s) (Q.map (w658516 s).val.toRingHom)
        (w544475.map _) (le_trans (by apply Polynomial.natDegree_map_le) w382668)
        (fun k => by
          rw [Polynomial.coeff_map, w894379]
          split_ifs
          · rw [map_one]; exact one_mem _
          · rw [w107972]; exact hle (w769612 k)
          · rw [map_zero]; exact zero_mem _)
        (Polynomial.IsRoot.map w378683)
      exact ⟨E, w716559, w865201, hE.trans (Nat.mul_le_mul w430404 hnb)⟩
  choose w045498 w870123 w333504 w009548 using w365541
  have w160903 : (fun j : Fin s => ∑ l, (((w771942 (r := r) e * S.left) (Sum.inl j) l : ℤ) : ℚ) * a l) = t' := by
    funext j
    simp only [w336269, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
    rfl
  have w799991 : ∑ l, (((w771942 (r := r) e * S.left) (Sum.inr 0) l : ℤ) : ℚ) * a l = S.v812463 0 := by
    simp only [w194413, Fin.cons_zero]; rfl
  have w683222 : ∀ j : Fin r, ∑ l, (((w771942 (r := r) e * S.left) (Sum.inr j.succ) l : ℤ) : ℚ) * a l =
      ∑ l, (S.left (Sum.inr j) l : ℚ) * a l := fun j => by simp only [w194413, Fin.cons_succ]
  refine ⟨{
    left := w771942 (r := r) e * S.left
    right := S.right * w887637 (r := r) e
    inv := ⟨?_, ?_, ?_, ?_⟩
    scale := h₀ ^ b * S.scale
    w087159 := ⟨mul_ne_zero (pow_ne_zero _ hh₀) S.w087159.1,
      (w581320 hX w222645 S.w087159.2 le_rfl).trans (Nat.pow_le_pow_right hX1 w272413)⟩
    eqn := Fin.cons (minpoly (w222586 s) (v671116 (C (h₀ ^ (b - 1) * S.scale)) * τ)) fun j => minpoly (w222586 s) (w045498 j)
    w211844 := fun i => ?_ }⟩
  · show w771942 (r := r) e * S.left * (S.right * w887637 (r := r) e) = 1
    calc w771942 (r := r) e * S.left * (S.right * w887637 (r := r) e) = w771942 (r := r) e * (S.left * S.right) * w887637 (r := r) e := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [S.inv.1, Matrix.mul_one, w107504]
  · show S.right * w887637 (r := r) e * (w771942 (r := r) e * S.left) = 1
    calc S.right * w887637 (r := r) e * (w771942 (r := r) e * S.left) = S.right * (w887637 (r := r) e * w771942 (r := r) e) * S.left := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [w127650, Matrix.mul_one, S.inv.2.1]
  · intro x l
    rcases x with i | j
    · rw [w336269]
      exact (w944928 hX (w681963 i) (S.inv.2.2.1 _ _) (S.inv.2.2.1 _ _)).trans
        (Nat.pow_le_pow_right hX1 (by omega))
    · rw [w194413]
      exact (S.inv.2.2.1 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · intro l x
    rcases x with i | j
    · rw [w210595]
      exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [w210991]
        exact (w754566 hX (by omega) w681963 (S.inv.2.2.2 _ _) (fun _ => S.inv.2.2.2 _ _)).trans
          (Nat.pow_le_pow_right hX1 w233372)
      · rw [w407462]
        exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩
      · exact (@w534046 X (w074487 b) (b * b) s w305217 w440553 _ w041525 hX (w430404.trans (Nat.le_mul_of_pos_left b hb))
          w069190).1.mono hX1 le_rfl (hbound _ (Nat.le_add_right _ _))
      · simp only [Fin.cons_zero]
        rw [w160903, w799991, show ((h₀ ^ b * S.scale : ℤ) : ℚ) * S.v812463 0 =
          (h₀ : ℚ) ^ b * S.scale * S.v812463 0 by push_cast; ring]
        exact w663764 χ t' hχ _ _ w490920
    · refine ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩
      · obtain ⟨E, w716559, w865201, hE⟩ := w333504 j
        exact (@w534046 X (w249736 b) (b * b) s E w865201 _ w716559 hX hE (w870123 j)).1.mono hX1 le_rfl
          (hbound _ (Nat.le_add_left _ _))
      · simp only [Fin.cons_succ]
        rw [w160903, w683222, show ((h₀ ^ b * S.scale : ℤ) : ℚ) * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l =
          (h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l by push_cast; ring]
        exact w663764 χ t' hχ _ _ (w009548 j)

end w439130.w966260.w930355.v633830

namespace w439130.w966260.w930355
open v633830

theorem w012254 : w596990 := by
  intro hSC w928473 w095606 w921091 _ w333706 _ w534046
  exact ⟨w888053, fun G _ hG X b s r d a S hd hX hdb hrel =>
    w785689 hSC w928473 w095606 w921091 w333706 w534046 hG S hd hX hdb hrel⟩

end w439130.w966260.w930355

import P.M83051

namespace w439130.w902588

open scoped Classical

namespace w010232

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E]

private theorem w086525 {P P' : w877358 k E} (h : P.R = P'.R) : P = P' := by
  cases P; cases P'; cases h; rfl

private noncomputable abbrev w017891 : MulAction (E ≃ₐ[F] E) (w877358 k E) where
  smul σ Q := Q.v412612 (w205338.v438354 σ)
  one_smul Q := w086525 <| by
    ext x
    exact Iff.rfl
  mul_smul σ τ Q := w086525 <| by
    ext x
    exact Iff.rfl

attribute [local instance] w017891

private theorem w937337 [FiniteDimensional F E] (σ : E ≃ₐ[F] E) (Q : w877358 k E) :
    (σ • Q).v746011 F = Q.v746011 F := w086525 <| by
  ext a
  change algebraMap F E a ∈ Q.R.comap _ ↔ algebraMap F E a ∈ Q.R
  simp [w205338.v438354]

private theorem w288711 (w382930 : w387124) [w030724 k E] (σ : E ≃ₐ[F] E) (Q : w877358 k E)
    (f : E) : (σ • Q).v121985 (σ f) = Q.v121985 f :=
  (w382930 k E E (w205338.v438354 σ) Q f).1

private theorem w365321 (w382930 : w387124) [w030724 k E] [FiniteDimensional F E]
    (σ : E ≃ₐ[F] E) (Q : w877358 k E) : (σ • Q).w444202 F = Q.w444202 F := by
  unfold w877358.w444202
  rw [w937337]
  have h := w288711 w382930 σ Q (algebraMap F E (Q.v746011 F).v901826)
  rw [AlgEquiv.commutes] at h
  rw [h]

private theorem w833959 (w232560 : w012624) (hSR : w971805) (w382930 : w387124)
    [FiniteDimensional F E] [IsGalois F E] [w030724 k F] [w030724 k E] (Q : w877358 k E) :
    Nat.card (MulAction.stabilizer (E ≃ₐ[F] E) Q) = Q.w444202 F := by
  obtain ⟨S, hS, hsum⟩ := hSR k F E (Q.v746011 F)
  have w092302 : ∀ Q' ∈ S, Q'.w444202 F = Q.w444202 F := by
    intro Q' hQ'
    obtain ⟨σ, rfl⟩ := w232560 k F E Q Q' ((hS Q').2 hQ').symm
    exact w365321 w382930 σ Q
  rw [Finset.sum_congr rfl w092302, Finset.sum_const, smul_eq_mul] at hsum
  have w168412 : MulAction.orbit (E ≃ₐ[F] E) Q = (S : Set (w877358 k E)) := by
    ext Q'
    simp only [MulAction.mem_orbit_iff, Finset.mem_coe, ← hS]
    constructor
    · rintro ⟨σ, rfl⟩
      exact w937337 σ Q
    · intro h
      exact w232560 k F E Q Q' h.symm
  have hidx := MulAction.index_stabilizer (E ≃ₐ[F] E) Q
  rw [w168412, Set.ncard_coe_finset] at hidx
  have hmul := (MulAction.stabilizer (E ≃ₐ[F] E) Q).card_mul_index
  rw [hidx, IsGalois.card_aut_eq_finrank, ← hsum, mul_comm (S.card)] at hmul
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨Q, (hS Q).1 rfl⟩
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

private theorem v511322 (Q : w877358 k E) : Q.v121985 0 = 0 := by
  have w181343 : {n : ℕ | ∃ h : (0 : E) ∈ Q.R, (⟨0, h⟩ : Q.R) ∈ (IsLocalRing.maximalIdeal Q.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨Q.R.zero_mem, Submodule.zero_mem _⟩
  unfold w877358.v121985 w877358.w600707
  split_ifs with h0
  · rw [w181343, Nat.sSup_of_not_bddAbove not_bddAbove_univ, Nat.cast_zero]
  · exact absurd Q.R.zero_mem h0

section w930170

variable (w174694 : w458836) (w896754 : w290944) (w699183 : w620385) [w030724 k E] (Q : w877358 k E)
include w174694 w699183

omit w174694 in
private theorem v976526 : Q.v121985 (1 : E) = 0 := by
  simpa using w699183 k E Q 1 one_ne_zero

private theorem w926864 {a : E} (ha : a ≠ 0) : Q.v121985 a⁻¹ = -Q.v121985 a := by
  have h := w174694 k E Q a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, v976526 w699183] at h
  omega

private theorem w621548 {n : ℤ} {a : E} (h : Q.v494659 n a) : Q.v494659 n (-a) := by
  unfold w877358.v494659 at *
  by_cases ha : a = 0
  · left
    simp [ha]
  right
  have hm1 : Q.v121985 (-1 : E) = 0 := by simpa using w699183 k E Q (-1) (by norm_num)
  rw [neg_eq_neg_one_mul, w174694 k E Q _ _ (by norm_num) ha, hm1, zero_add]
  exact h.resolve_left ha

include w896754 in
private theorem w305260 {n : ℤ} {a b : E} (ha : Q.v494659 n a) (hb : Q.v494659 n b) : Q.v494659 n (a - b) := by
  rw [sub_eq_add_neg]
  exact w896754 k E Q n a (-b) ha (w621548 w174694 w699183 Q hb)

omit w699183 in
private theorem w058150 {m n : ℤ} {a b : E} (ha : Q.v494659 m a) (hb : Q.v494659 n b) :
    Q.v494659 (m + n) (a * b) := by
  unfold w877358.v494659 at *
  by_cases a0 : a = 0
  · left
    simp [a0]
  by_cases w277002 : b = 0
  · left
    simp [w277002]
  right
  rw [w174694 k E Q a b a0 w277002]
  have := ha.resolve_left a0
  have := hb.resolve_left w277002
  omega

omit w174694 w699183 [w030724 k E] in
private theorem w826404 {m n : ℤ} {a : E} (hmn : m ≤ n) (h : Q.v494659 n a) : Q.v494659 m a := by
  unfold w877358.v494659 at *
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (hmn.trans h)

omit w174694 w699183 [w030724 k E] in
private theorem w672587 {d : E} (h : ∀ j : ℕ, Q.v494659 j d) : d = 0 := by
  by_contra hd
  have h1 := (h ((Q.v121985 d).toNat + 1)).resolve_left hd
  have h2 := Int.self_le_toNat (Q.v121985 d)
  push_cast at h1
  omega

include w896754 in
private theorem w566165 {a b : E} (ha : Q.v121985 a = 1) (a0 : a ≠ 0) (hb : Q.v494659 2 b) :
    a + b ≠ 0 ∧ Q.v121985 (a + b) = 1 := by
  have hnot : ¬ Q.v494659 2 (a + b) := by
    intro h
    have h' : Q.v494659 2 a := by simpa using w305260 w174694 w896754 w699183 Q h hb
    have := h'.resolve_left a0
    omega
  have hab : a + b ≠ 0 := fun h => hnot (Or.inl h)
  have h1 : Q.v494659 1 (a + b) :=
    w896754 k E Q 1 a b (Or.inr ha.ge) (w826404 Q (by norm_num) hb)
  refine ⟨hab, ?_⟩
  have := h1.resolve_left hab
  have : ¬ 2 ≤ Q.v121985 (a + b) := fun h => hnot (Or.inr h)
  omega

end w930170

section Fix

variable (w382930 : w387124) (w174694 : w458836) (w896754 : w290944) (w699183 : w620385) (w361248 : w424825)
  [w030724 k E] (Q : w877358 k E)

include w382930 in
private theorem w130588 {σ : E ≃ₐ[F] E} (hσ : σ • Q = Q) (f : E) : Q.v121985 (σ f) = Q.v121985 f := by
  have h := w288711 w382930 σ Q f
  rwa [hσ] at h

include w382930 in
private theorem w748923 {σ : E ≃ₐ[F] E} (hσ : σ • Q = Q) {n : ℤ} {a : E} (h : Q.v494659 n a) :
    Q.v494659 n (σ a) := by
  unfold w877358.v494659 at *
  rcases h with h | h
  · left
    simp [h]
  · right
    rwa [w130588 w382930 Q hσ]

include w382930 w174694 w896754 w699183 w361248 in
private theorem w944484 [FiniteDimensional F E] (z : E) (hz : Q.v121985 z = 1)
    (ρ : E ≃ₐ[F] E) (hρ : ρ • Q = Q) (h2 : Q.v494659 2 (ρ z - z)) : ρ = 1 := by
  have z0 : z ≠ 0 := by
    rintro rfl
    rw [v511322] at hz
    exact zero_ne_one hz
  have w462571 : ∀ n : ℕ, (ρ ^ n) • Q = Q ∧ Q.v494659 2 ((ρ ^ n) z - z) := by
    intro n
    induction n with
    | zero => exact ⟨one_smul _ Q, Or.inl (by simp)⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ', mul_smul, ih.1, hρ], ?_⟩
      have he : (ρ ^ (n + 1)) z - z = ρ ((ρ ^ n) z - z) + (ρ z - z) := by
        rw [pow_succ', AlgEquiv.mul_apply, map_sub]
        ring
      rw [he]
      exact w896754 k E Q 2 _ _ (w748923 w382930 Q hρ ih.2) h2
  set m := orderOf ρ with hm
  have hm0 : 0 < m := orderOf_pos ρ
  set w := ∑ n ∈ Finset.range m, (ρ ^ n) z with hw
  have w013895 : ρ w = w := by
    have h1 := Finset.sum_range_succ' (fun n => (ρ ^ n) z) m
    rw [Finset.sum_range_succ, pow_orderOf_eq_one, pow_zero] at h1
    rw [hw, map_sum]
    simp only [← AlgEquiv.mul_apply, ← pow_succ']
    exact (add_right_cancel h1).symm
  have hwz : w = algebraMap k E (m : k) * z + ∑ n ∈ Finset.range m, ((ρ ^ n) z - z) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, map_natCast, nsmul_eq_mul,
      hw]
    ring
  have w062960 : (m : k) ≠ 0 := by
    have := (inferInstance : w030724 k E).w734117
    exact_mod_cast hm0.ne'
  have w917482 : Q.v121985 (algebraMap k E (m : k) * z) = 1 := by
    rw [w174694 k E Q _ _ ((map_ne_zero _).mpr w062960) z0, w699183 k E Q _ w062960, hz, zero_add]
  have hsum : Q.v494659 2 (∑ n ∈ Finset.range m, ((ρ ^ n) z - z)) :=
    Finset.sum_induction _ (Q.v494659 2) (fun a b ha hb => w896754 k E Q 2 a b ha hb) (Or.inl rfl)
      (fun n _ => (w462571 n).2)
  obtain ⟨w579066, hw1⟩ := w566165 w174694 w896754 w699183 Q w917482
    (mul_ne_zero ((map_ne_zero _).mpr w062960) z0) hsum
  rw [← hwz] at w579066 hw1
  have hconst : ∀ c : k, ρ (algebraMap k E c) = algebraMap k E c := fun c => by
    rw [IsScalarTower.algebraMap_apply k F E, AlgEquiv.commutes]
  have w424931 : ∀ j : ℕ, ∀ f : E, Q.v494659 0 f → Q.v494659 j (ρ f - f) := by
    intro j
    induction j with
    | zero =>
      intro f hf
      simpa using w305260 w174694 w896754 w699183 Q (w748923 w382930 Q hρ hf) hf
    | succ j ih =>
      intro f hf
      have hc := w361248 k E Q f hf
      obtain ⟨f1, hf1⟩ : ∃ f1, f1 = (f - algebraMap k E (Q.val f)) / w := ⟨_, rfl⟩
      have hfe : f = algebraMap k E (Q.val f) + w * f1 := by
        rw [hf1, mul_div_cancel₀ _ w579066]
        ring
      have w534891 : Q.v494659 0 f1 := by
        have hwi : Q.v494659 (-1) w⁻¹ := Or.inr (by rw [w926864 w174694 w699183 Q w579066, hw1])
        have := w058150 w174694 Q hc hwi
        rw [hf1, div_eq_mul_inv]
        simpa using this
      have key : ρ f - f = w * (ρ f1 - f1) := by
        rw [hfe, map_add, map_mul, w013895, hconst]
        ring
      rw [key]
      have := w058150 w174694 Q (Or.inr hw1.ge : Q.v494659 1 w) (ih f1 w534891)
      push_cast
      rwa [add_comm]
  have hfix : ∀ f : E, Q.v494659 0 f → ρ f = f := fun f hf =>
    sub_eq_zero.mp (w672587 Q fun j => w424931 j f hf)
  ext f
  rw [AlgEquiv.one_apply]
  by_cases hf : Q.v494659 0 f
  · exact hfix f hf
  have w085608 : f ≠ 0 := fun h => hf (Or.inl h)
  have hfi : Q.v494659 0 f⁻¹ := by
    right
    have : Q.v121985 f < 0 := by
      by_contra h
      exact hf (Or.inr (not_lt.mp h))
    rw [w926864 w174694 w699183 Q w085608]
    omega
  have := hfix f⁻¹ hfi
  rwa [map_inv₀, inv_inj] at this

include w382930 w174694 w896754 w699183 w361248 in
private theorem w977335 [FiniteDimensional F E] (z : E) (hz : Q.v121985 z = 1)
    (σ τ : E ≃ₐ[F] E) (hσ : σ • Q = Q) (hτ : τ • Q = Q)
    (w573381 : Q.val (σ z / z) = Q.val (τ z / z)) : σ = τ := by
  have z0 : z ≠ 0 := by
    rintro rfl
    rw [v511322] at hz
    exact zero_ne_one hz
  have hτi : τ⁻¹ • Q = Q := by rw [inv_smul_eq_iff, hτ]
  have hρ : (τ⁻¹ * σ) • Q = Q := by rw [mul_smul, hσ, hτi]
  have hunit : ∀ {φ : E ≃ₐ[F] E}, φ • Q = Q → Q.v494659 0 (φ z / z) := by
    intro φ hφ
    right
    have w425015 : φ z ≠ 0 := (map_ne_zero φ).mpr z0
    rw [div_eq_mul_inv, w174694 k E Q _ _ w425015 (inv_ne_zero z0), w926864 w174694 w699183 Q z0,
      w130588 w382930 Q hφ, hz]
    norm_num
  have hu := w361248 k E Q _ (hunit hσ)
  have hv' := w361248 k E Q _ (hunit hτ)
  rw [w573381] at hu
  have hd : Q.v494659 1 (σ z / z - τ z / z) := by
    have := w305260 w174694 w896754 w699183 Q hu hv'
    simpa using this
  have h2 : Q.v494659 2 (σ z - τ z) := by
    have := w058150 w174694 Q (Or.inr hz.ge : Q.v494659 1 z) hd
    have he : z * (σ z / z - τ z / z) = σ z - τ z := by
      field_simp
    rw [he] at this
    simpa using this
  have h2' : Q.v494659 2 ((τ⁻¹ * σ) z - z) := by
    have := w748923 w382930 Q hτi h2
    rwa [map_sub, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply] at this
  have := w944484 w382930 w174694 w896754 w699183 w361248 Q z hz (τ⁻¹ * σ) hρ h2'
  exact (inv_mul_eq_one.mp this).symm

end Fix

end w010232

theorem w107679 : w834084 := by
  intro w232560 hSR _ w382930 _ _ _ w174694 w896754 w699183 _ w361248 k F E _ _ _ _ _ _ _ _ _ _ _ Q z hz
  exact ⟨w010232.w833959 w232560 hSR w382930 Q, fun σ τ hσ hτ w573381 =>
    w010232.w977335 w382930 w174694 w896754 w699183 w361248 Q z hz σ τ hσ hτ w573381⟩

end w439130.w902588

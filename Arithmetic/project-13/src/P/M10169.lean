import P.M66232

noncomputable section
namespace w439130.w906888.w434035
open NumberField Module w439130.w906888

variable {F : Type} [Field F] [NumberField F]

theorem w871892 {r : ℕ} (s : Fin r → 𝓞 F) (x : Finset (Fin r) → ℝ)
    (hx : ∀ φ : F →+* ℂ, ∑ J, (x J : ℂ) * w733528 (fun i => φ (s i)) ∅ J = 0)
    (i : Free.ChooseBasisIndex ℤ (𝓞 F)) :
    ∑ J, ((RingOfIntegers.basis F).repr (w733528 s ∅ J) i : ℝ) * x J = 0 := by
  classical
  set ω := RingOfIntegers.basis F
  set bQ := integralBasis F
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)) = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, ← Module.finrank_eq_card_basis bQ]
  let e : Free.ChooseBasisIndex ℤ (𝓞 F) ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  let E := Algebra.embeddingsMatrixReindex ℚ ℂ bQ e
  have hE : E.det ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis ℚ bQ
    have := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bQ e
    rw [h0, zero_pow two_ne_zero] at this
    exact (map_eq_zero _).1 this
  let v : Free.ChooseBasisIndex ℤ (𝓞 F) → ℂ :=
    fun k => ∑ J, ((ω.repr (w733528 s ∅ J) k : ℤ) : ℂ) * (x J : ℂ)
  have w573381 : Matrix.vecMul v E = 0 := by
    funext j
    have hφ := hx ((e j : F →ₐ[ℚ] ℂ) : F →+* ℂ)
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, E, Algebra.embeddingsMatrixReindex,
      Algebra.embeddingsMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.symm_symm, v]
    rw [← hφ]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    have w513829 : ((w733528 s ∅ J : 𝓞 F) : F) = ∑ k, ((ω.repr (w733528 s ∅ J) k : ℤ) : F) * (bQ k) := by
      conv_lhs => rw [← ω.sum_repr (w733528 s ∅ J)]
      simp [bQ, integralBasis_apply, zsmul_eq_mul]
      rfl
    have w176813 : w733528 (fun i => (e j : F →ₐ[ℚ] ℂ) (s i : F)) ∅ J =
        (e j : F →ₐ[ℚ] ℂ) ((w733528 s ∅ J : 𝓞 F) : F) := by
      simp [w719320, map_prod]
    simp only [RingHom.coe_coe] at w176813 ⊢
    rw [w176813, w513829, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_intCast, Equiv.refl_symm, Equiv.refl_apply]
    ring
  have w961853 := Matrix.eq_zero_of_vecMul_eq_zero hE w573381
  have w731994 : v i = 0 := congrFun w961853 i
  have : ((∑ J, ((ω.repr (w733528 s ∅ J) i : ℤ) : ℝ) * x J : ℝ) : ℂ) = 0 := by
    rw [← w731994]; push_cast; rfl
  exact_mod_cast this

theorem w263839 (y : Free.ChooseBasisIndex ℤ (𝓞 F) → ℝ) :
    ∃ Y : F →ₗ[ℚ] ℝ, ∀ x : 𝓞 F, Y (x : F) = ∑ i, y i * ((RingOfIntegers.basis F).repr x i : ℝ) := by
  refine ⟨∑ i, y i • ((Algebra.linearMap ℚ ℝ).comp ((integralBasis F).coord i)), fun x => ?_⟩
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, Basis.coord_apply, smul_eq_mul,
    RingOfIntegers.coe_eq_algebraMap, integralBasis_repr_apply]
  simp

theorem w418038 (I : AddSubgroup (𝓞 F)) (x₀ : 𝓞 F) (hx₀ : x₀ ∉ I) :
    ∃ Y : F →ₗ[ℚ] ℝ, (∀ x ∈ I, ∃ m : ℤ, Y (x : F) = m) ∧ ¬ ∃ m : ℤ, Y (x₀ : F) = m := by
  classical
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x₀ : 𝓞 F ⧸ I)) (mt (QuotientAddGroup.eq_zero_iff x₀).1 hx₀)
  let ψ : 𝓞 F →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' I)
  choose q hq using fun i => QuotientAddGroup.mk_surjective (ψ (RingOfIntegers.basis F i))
  obtain ⟨Y, hY⟩ := w263839 (F := F) (fun i => (q i : ℝ))
  let v : 𝓞 F → ℚ := fun x => ∑ i, q i * ((RingOfIntegers.basis F).repr x i : ℚ)
  have w082042 : ∀ x : 𝓞 F, Y (x : F) = (v x : ℝ) := fun x => by
    rw [hY]; simp [v]
  have key : ∀ x : 𝓞 F, ψ x = (QuotientAddGroup.mk' _ : ℚ →+ AddCircle (1 : ℚ)) (v x) := by
    intro x
    conv_lhs => rw [← (RingOfIntegers.basis F).sum_repr x]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, ← hq i, mul_comm, ← zsmul_eq_mul, map_zsmul]
    rfl
  have hint : ∀ x : 𝓞 F, ψ x = 0 ↔ ∃ m : ℤ, Y (x : F) = m := by
    intro x
    rw [key, w082042]
    change ((v x : ℚ) : AddCircle (1 : ℚ)) = 0 ↔ _
    rw [AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, by rw [← hn]; simp⟩
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have : (v x : ℝ) = ((m : ℚ) : ℝ) := by rw [hm]; simp
      rw [Rat.cast_injective this]; simp
  refine ⟨Y, fun x hx => (hint x).1 ?_, fun h => hχ ((hint x₀).2 h)⟩
  change χ (QuotientAddGroup.mk' I x) = 0
  rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff x).2 hx, map_zero]

theorem w408004 {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F)
    (e : Fin a ↪ Fin r) (w671154 : ∀ j, s (e j) = sc j) (c : Fin (finrank ℚ F) → Finset (Fin a) → ℤ)
    (G : ℝ) (hG : 0 < G) (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((v080867 sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (w166348 C w023567 Λ : ℝ) (w019283 : 0 < w166348) (hC : 0 ≤ C)
    (w534046 : ∀ J, house ((w733528 s ∅ J : 𝓞 F) : F) ≤ w023567)
    (w359813 : ∀ (Y : F →ₗ[ℚ] ℝ) (ξ : Finset (Fin r) → ℤ) (η : ℝ), 0 ≤ η → η ≤ w166348 →
      (∀ J, |(ξ J : ℝ) - Y ((w733528 s ∅ J : 𝓞 F) : F)| ≤ η) →
      ∃ h : F, w285693 (id : 𝓞 F → 𝓞 F) h ∧
        ∀ x : F, |Y x - (Algebra.trace ℚ F (h * x) : ℝ)| ≤ η * C * house x)
    (w740289 : w166348 * (1 + C * w023567) < 1) (hKC : w312954)
    (w453616 : ((2 : ℝ) ^ r) ^ 2 / w166348 ≤ Real.exp Λ) (w099661 : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ) :
    w899539 s Λ := by
  classical
  set ω := RingOfIntegers.basis F with hω
  have w430188 : ∀ (c : Finset (Fin r) → ℤ) i,
      ω.repr (v080867 s c) i = ∑ J, c J * ω.repr (w733528 s ∅ J) i := by
    intro c i
    simp only [v080867, w719320, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      ← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  have w579418 : ∀ c : Finset (Fin r) → ℤ, (∀ i, ∑ J, c J * ω.repr (w733528 s ∅ J) i = 0) →
      v080867 s c = 0 := by
    intro c h
    refine (LinearEquiv.map_eq_zero_iff ω.repr).1 (Finsupp.ext fun i => ?_)
    rw [w430188, h i, Finsupp.coe_zero, Pi.zero_apply]
  have w932633 : ∀ (h : F) (c : Finset (Fin r) → ℤ), Algebra.trace ℚ F (h * ((v080867 s c : 𝓞 F) : F)) =
      ∑ J, (c J : ℚ) * Algebra.trace ℚ F (h * (w733528 s ∅ J : 𝓞 F)) := by
    intro h c
    rw [w795500, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, w165344]
  let w240417 : Finset (Fin r) ≃ Fin (2 ^ r) := Fintype.equivFinOfCardEq (by simp)
  let eι := Fintype.equivFin (Free.ChooseBasisIndex ℤ (𝓞 F))
  let M : Matrix (Fin (Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)))) (Fin (2 ^ r)) ℤ :=
    Matrix.of fun i j => ω.repr (w733528 s ∅ (w240417.symm j)) (eι.symm i)
  have hmul : ∀ k : Fin (2 ^ r) → ℤ, M.mulVec k = 0 → v080867 s (k ∘ w240417) = 0 := by
    intro k hk
    refine w579418 _ fun i => ?_
    have h1 := congrFun hk (eι i)
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Equiv.symm_apply_apply,
      Pi.zero_apply] at h1
    rw [← h1, ← Equiv.sum_comp w240417]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp [mul_comm]
  have hK := hKC (Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F))) (2 ^ r) M w166348 w019283 (by
    intro ξ y w786090 k hk
    obtain ⟨Y, hY⟩ := w263839 (fun i => y (eι i))
    have w033702 : ∀ J, Y ((w733528 s ∅ J : 𝓞 F) : F) = ∑ i', y i' * (M i' (w240417 J) : ℝ) := by
      intro J
      rw [hY, ← Equiv.sum_comp eι]
      simp [M, hω]
    obtain ⟨h, w052748, w658129⟩ := w359813 Y (ξ ∘ w240417) w166348 w019283.le le_rfl (fun J => by
      rw [w033702]; exact w786090 (w240417 J))
    choose m hm using fun J => w052748 (w733528 s ∅ J)
    have heq : ∀ J, ξ (w240417 J) = m J := by
      intro J
      have h1 := w658129 ((w733528 s ∅ J : 𝓞 F) : F)
      have h2 : |(ξ (w240417 J) : ℝ) - Y ((w733528 s ∅ J : 𝓞 F) : F)| ≤ w166348 := by
        rw [w033702]; exact w786090 (w240417 J)
      have h3 : ((Algebra.trace ℚ F (h * ((w733528 s ∅ J : 𝓞 F) : F)) : ℚ) : ℝ) = (m J : ℝ) := by
        have := hm J; simp only [id] at this; rw [this]; simp
      rw [h3] at h1
      have h4 : w166348 * C * house ((w733528 s ∅ J : 𝓞 F) : F) ≤ w166348 * C * w023567 :=
        mul_le_mul_of_nonneg_left (w534046 J) (by positivity)
      have h5 : |((ξ (w240417 J) - m J : ℤ) : ℝ)| < 1 := by
        push_cast
        calc |(ξ (w240417 J) : ℝ) - m J|
            = |((ξ (w240417 J) : ℝ) - Y ((w733528 s ∅ J : 𝓞 F) : F)) +
                (Y ((w733528 s ∅ J : 𝓞 F) : F) - m J)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
          _ < 1 := by nlinarith
      have w911673 : |ξ (w240417 J) - m J| < 1 := by exact_mod_cast h5
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 w911673)
    have w573381 := hmul k hk
    have ht := w932633 h (k ∘ w240417)
    rw [w573381] at ht
    have h0 : ((0 : 𝓞 F) : F) = 0 := by simp
    rw [h0, mul_zero, map_zero] at ht
    have h7 : ((∑ J, m J * (k ∘ w240417) J : ℤ) : ℚ) = 0 := by
      push_cast
      rw [ht]
      refine Finset.sum_congr rfl fun J _ => ?_
      have := hm J; simp only [id] at this; rw [this]; ring
    have w376869 : ∑ J, m J * (k ∘ w240417) J = 0 := by exact_mod_cast h7
    rw [dotProduct, ← Equiv.sum_comp w240417, ← w376869]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [heq]; rfl)
  have w752278 : ∀ x : Finset (Fin r) → ℝ, (∀ φ : F →+* ℂ,
      ∑ J, (x J : ℂ) * w733528 (fun i => φ (s i)) ∅ J = 0) →
      ∃ c, v080867 s c = 0 ∧ ∀ J, |x J - c J| ≤ Real.exp Λ := by
    intro x hx
    obtain ⟨k, w532320, w453312⟩ := hK (x ∘ w240417.symm) (fun i => by
      have h1 := w871892 s x hx (eι.symm i)
      rw [← h1, ← Equiv.sum_comp w240417]
      refine Finset.sum_congr rfl fun J _ => ?_
      simp [M, mul_comm, hω])
    refine ⟨k ∘ w240417, hmul k w532320, fun J => ?_⟩
    have h1 := w453312 (w240417 J)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
    refine h1.trans (le_trans ?_ w453616)
    push_cast
    rfl
  have hvadd : ∀ c c' : Finset (Fin r) → ℤ, v080867 s (c + c') = v080867 s c + v080867 s c' := by
    intro c c'
    simp [v080867, add_mul, Finset.sum_add_distrib]
  have w018716 : ∀ x : 𝓞 F, ∃ c, v080867 s c = x := by
    let V : (Finset (Fin r) → ℤ) →+ 𝓞 F :=
      { toFun := fun c => v080867 s c
        map_zero' := by simp [v080867]
        map_add' := hvadd }
    intro x₀
    by_contra hno
    have hx₀ : x₀ ∉ V.range := fun ⟨c, hc⟩ => hno ⟨c, hc⟩
    obtain ⟨Y, w558248, w108896⟩ := w418038 V.range x₀ hx₀
    have hmono : ∀ J, w733528 s ∅ J ∈ V.range := fun J => ⟨Pi.single J 1, by
      simp [V, v080867, Pi.single_apply]⟩
    choose ξ hξ using fun J => w558248 _ (hmono J)
    obtain ⟨h, w052748, w658129⟩ := w359813 Y ξ 0 le_rfl w019283.le (fun J => by rw [hξ J]; simp)
    obtain ⟨m, hm⟩ := w052748 x₀
    refine w108896 ⟨m, ?_⟩
    have h1 := w658129 (x₀ : F)
    rw [zero_mul, zero_mul] at h1
    have h2 := abs_nonpos_iff.1 h1
    simp only [id] at hm
    rw [hm] at h2
    push_cast at h2
    linarith
  refine ⟨fun x => ?_, w752278⟩
  let q : Fin (finrank ℚ F) → ℝ := fun i => ((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ)
  let P : Fin (finrank ℚ F) → Finset (Fin r) → ℝ :=
    fun i J => ∑ J', if J'.map e = J then (c i J' : ℝ) else 0
  let X : Finset (Fin r) → ℝ := fun J => ∑ i, q i * P i J
  have hPc : ∀ i J, ((P i J : ℝ) : ℂ) = ∑ J', if J'.map e = J then (c i J' : ℂ) else 0 := by
    intro i J
    simp only [P]
    push_cast
    refine Finset.sum_congr rfl fun J' _ => ?_
    split_ifs <;> simp
  have w077374 : ∀ i (w : Finset (Fin r) → ℂ),
      ∑ J, ((P i J : ℝ) : ℂ) * w J = ∑ J', (c i J' : ℂ) * w (J'.map e) := by
    intro i w
    simp_rw [hPc, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J' _ => ?_
    simp [ite_mul, Finset.sum_ite_eq]
  have w704251 : ∀ i J, |P i J| ≤ 2 * G := by
    intro i J
    by_cases w513829 : ∃ J' : Finset (Fin a), J'.map e = J
    · obtain ⟨J', rfl⟩ := w513829
      have : P i (J'.map e) = c i J' := by
        simp only [P]
        rw [Finset.sum_eq_single J']
        · simp
        · intro w196975 _ w713276; simp [Finset.map_inj, w713276]
        · simp
      rw [this]; exact hc i J'
    · push_neg at w513829
      have : P i J = 0 := Finset.sum_eq_zero fun J' _ => by simp [w513829 J']
      rw [this, abs_zero]; linarith
  obtain ⟨c₀, hc₀⟩ := w018716 x
  have w176813 : ∀ (φ : F →+* ℂ) J, w733528 (fun i => φ (s i)) ∅ J = φ ((w733528 s ∅ J : 𝓞 F) : F) := by
    intro φ J; simp [w719320, map_prod]
  have hrel : ∀ φ : F →+* ℂ,
      ∑ J, (((X J - c₀ J : ℝ)) : ℂ) * w733528 (fun i => φ (s i)) ∅ J = 0 := by
    intro φ
    simp_rw [w176813]
    push_cast
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    have h1 : ∑ J, (c₀ J : ℂ) * φ ((w733528 s ∅ J : 𝓞 F) : F) = φ (x : F) := by
      rw [← hc₀, w795500, map_sum]; simp
    rw [h1]
    have h2 : ∀ i, ∑ J, (q i : ℂ) * (((P i J : ℝ) : ℂ) * φ ((w733528 s ∅ J : 𝓞 F) : F)) =
        (q i : ℂ) * φ ((v080867 sc (c i) : 𝓞 F) : F) := by
      intro i
      rw [← Finset.mul_sum, w077374 i (fun J => φ ((w733528 s ∅ J : 𝓞 F) : F))]
      congr 1
      rw [w795500, map_sum]
      refine Finset.sum_congr rfl fun J' _ => ?_
      rw [w059988 s sc e w671154]; simp
    have h3 : ∑ J, ((X J : ℝ) : ℂ) * φ ((w733528 s ∅ J : 𝓞 F) : F) =
        ∑ i, (q i : ℂ) * φ ((v080867 sc (c i) : 𝓞 F) : F) := by
      simp only [X]
      push_cast
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => h2 i
    rw [h3]
    conv_rhs => rw [w199906 hb (x : F)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Rat.smul_def, q]
  obtain ⟨c₁, w323533, hc₁⟩ := w752278 (fun J => X J - c₀ J) hrel
  refine ⟨c₀ + c₁, by rw [hvadd, hc₀, w323533, add_zero], fun J => ?_⟩
  have hq : ∀ i, |q i| ≤ finrank ℚ F * (4 / G * house (x : F)) := by
    intro i
    have w521748 : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
    refine (w637302 _).trans (mul_le_mul_of_nonneg_left ((house_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right w521748 (house_nonneg _))) (Nat.cast_nonneg _))
  have hX : |X J| ≤ Real.exp Λ * house (x : F) := by
    have hhx := house_nonneg (x : F)
    calc |X J| ≤ ∑ i, |q i * P i J| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (finrank ℚ F), finrank ℚ F * (4 / G * house (x : F)) * (2 * G) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hq i) (w704251 i J) (abs_nonneg _) (by positivity)
      _ = 8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) := by
          simp [Finset.card_univ]; field_simp; ring
      _ ≤ Real.exp Λ * house (x : F) := mul_le_mul_of_nonneg_right w099661 hhx
  have h1 := hc₁ J
  simp only [Pi.add_apply, Int.cast_add]
  calc |(c₀ J : ℝ) + c₁ J| = |X J - (X J - c₀ J - c₁ J)| := by ring_nf
    _ ≤ |X J| + |X J - c₀ J - c₁ J| := abs_sub _ _
    _ ≤ Real.exp Λ * house (x : F) + Real.exp Λ := add_le_add hX h1
    _ = Real.exp Λ * (1 + house (x : F)) := by ring

theorem w187770 {r : ℕ} (s : Fin r → 𝓞 F) {A B : Finset (Fin r)} (hAB : Disjoint A B) :
    ((w733528 s ∅ (A ∪ B) : 𝓞 F) : F) = ((w733528 s ∅ A : 𝓞 F) : F) * ((w733528 s ∅ B : 𝓞 F) : F) := by
  simp [w719320, Finset.prod_union hAB]

theorem w369947 {r : ℕ} (t : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    house ((v080867 t c : 𝓞 F) : F) ≤ ∑ J, |(c J : ℝ)| * house ((w733528 t ∅ J : 𝓞 F) : F) := by
  rw [w795500]
  refine (house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast, Int.cast_abs]

theorem w385502 {r a₁ a₃ a₄ : ℕ} (s : Fin r → 𝓞 F)
    (sc : Fin a₁ → 𝓞 F) (e₁ : Fin a₁ ↪ Fin r) (w505505 : ∀ j, s (e₁ j) = sc j)
    (w589363 : Fin a₃ → 𝓞 F) (e₃ : Fin a₃ ↪ Fin r) (w513788 : ∀ j, s (e₃ j) = w589363 j)
    (w109547 : Fin a₄ → 𝓞 F) (e₄ : Fin a₄ ↪ Fin r) (w125434 : ∀ j, s (e₄ j) = w109547 j)
    (hdisj : ∀ i j, e₁ i ≠ e₄ j) (c : Fin (finrank ℚ F) → Finset (Fin a₁) → ℤ) (G : ℝ)
    (hG : 0 < G) (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((v080867 sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (w514821 : ∀ i, house ((v080867 sc (c i) : 𝓞 F) : F) ≤ 2 * G)
    (h : F) (hh : w285693 (fun i => v080867 sc (c i)) h) (ξ : Finset (Fin r) → ℤ) (η : ℝ)
    (hξ : ∀ J, |((Algebra.trace ℚ F (h * (w733528 s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤ η)
    (a : 𝓞 F) (ε : ℝ) (w659569 : w459751 (id : 𝓞 F → 𝓞 F) ((a : F) * h) ε) (w439279 w527224 w654880 : ℝ)
    (hfin : ∀ x : 𝓞 F, ∃ cf, a ∣ x - v080867 w589363 cf ∧ ∀ J, |(cf J : ℝ)| ≤ w439279)
    (hHT : ∀ J, house ((w733528 w589363 ∅ J : 𝓞 F) : F) ≤ w527224)
    (hinf : ∀ x : 𝓞 F, ∃ (ci : Fin (finrank ℚ F) → Finset (Fin a₄) → ℤ) (x₁ : 𝓞 F),
      a * x = ∑ i, v080867 w109547 (ci i) * v080867 sc (c i) + a * x₁ ∧ house (x₁ : F) ≤ w654880 ∧
      ∀ i J, |(ci i J : ℝ)| ≤ w654880 * (1 + house ((a * x : 𝓞 F) : F)))
    (x : 𝓞 F) : ∃ m : ℤ, |((Algebra.trace ℚ F (h * x) : ℚ) : ℝ) - m| ≤
      2 ^ a₃ * w439279 * η + finrank ℚ F * 2 ^ a₄ *
        (w654880 * (1 + (finrank ℚ F * (2 * G) + 2 ^ a₃ * w439279 * w527224))) * 2 ^ a₁ * (2 * G) * η +
      finrank ℚ F * ε * w654880 := by
  classical
  have hη : 0 ≤ η := (abs_nonneg _).trans (hξ ∅)
  have w670538 : 0 ≤ w654880 := by
    obtain ⟨_, x₁, _, hx₁, _⟩ := hinf 0
    exact (house_nonneg _).trans hx₁
  have hBf : 0 ≤ w439279 := by
    obtain ⟨cf, _, hcf⟩ := hfin 0
    exact (abs_nonneg _).trans (hcf ∅)
  have w377144 : 0 ≤ w527224 := (house_nonneg _).trans (hHT ∅)
  let q : Fin (finrank ℚ F) → ℚ := fun i => Algebra.trace ℚ F (b' i * (x : F))
  let x' : 𝓞 F := x - ∑ i, ⌊q i⌋ • v080867 sc (c i)
  have w861830 : ((x' : 𝓞 F) : F) = (x : F) - ∑ i,
      ((⌊q i⌋ : ℤ) : ℚ) • ((v080867 sc (c i) : 𝓞 F) : F) := by
    simp [x', Rat.smul_def]
  have w895565 : ((x' : 𝓞 F) : F) = ∑ i, (q i - ⌊q i⌋ : ℚ) • ((v080867 sc (c i) : 𝓞 F) : F) := by
    rw [w861830]
    conv_lhs => enter [1]; rw [w199906 hb (x : F)]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  have w818794 : house ((x' : 𝓞 F) : F) ≤ finrank ℚ F * (2 * G) := by
    rw [w895565]
    refine (house_sum_le_sum_house _ _).trans ?_
    calc ∑ i, house ((q i - ⌊q i⌋ : ℚ) • ((v080867 sc (c i) : 𝓞 F) : F))
        ≤ ∑ _i : Fin (finrank ℚ F), 2 * G := by
          refine Finset.sum_le_sum fun i _ => (w867182 _ _).trans ?_
          have h0 : (q i - ⌊q i⌋ : ℚ) = Int.fract (q i) := rfl
          have h1 : |((q i - ⌊q i⌋ : ℚ) : ℝ)| ≤ 1 := by
            rw [h0, abs_le]
            constructor
            · have : (0 : ℝ) ≤ ((Int.fract (q i) : ℚ) : ℝ) := Rat.cast_nonneg.2 (Int.fract_nonneg _)
              linarith
            · exact_mod_cast (Int.fract_lt_one (q i)).le
          calc |((q i - ⌊q i⌋ : ℚ) : ℝ)| * house ((v080867 sc (c i) : 𝓞 F) : F) ≤ 1 * (2 * G) :=
                mul_le_mul h1 (w514821 i) (house_nonneg _) zero_le_one
            _ = 2 * G := one_mul _
      _ = finrank ℚ F * (2 * G) := by simp [Finset.card_univ]
  choose n hn using hh
  have w637911 : ((Algebra.trace ℚ F (h * x) : ℚ) : ℝ) =
      ((∑ i, ⌊q i⌋ * n i : ℤ) : ℝ) + ((Algebra.trace ℚ F (h * (x' : F)) : ℚ) : ℝ) := by
    have : (x : F) = (x' : F) + ∑ i, ((⌊q i⌋ : ℤ) : F) * ((v080867 sc (c i) : 𝓞 F) : F) := by
      rw [w861830]; simp [Rat.smul_def]
    rw [this, mul_add, map_add, Finset.mul_sum, map_sum]
    push_cast
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, w165344, hn i]
    push_cast; ring
  obtain ⟨cf, ⟨z, hz⟩, hcf⟩ := hfin x'
  obtain ⟨ci, z₁, hz₁, w405674, hci⟩ := hinf z
  obtain ⟨δ, hδ, w797538⟩ := w659569
  have w735866 : house ((v080867 w589363 cf : 𝓞 F) : F) ≤ 2 ^ a₃ * w439279 * w527224 := by
    refine (w369947 w589363 cf).trans ?_
    calc ∑ J, |(cf J : ℝ)| * house ((w733528 w589363 ∅ J : 𝓞 F) : F) ≤ ∑ _J : Finset (Fin a₃), w439279 * w527224 :=
          Finset.sum_le_sum fun J _ => mul_le_mul (hcf J) (hHT J) (house_nonneg _) hBf
      _ = 2 ^ a₃ * w439279 * w527224 := by simp [Finset.card_univ]; ring
  have w852336 : house ((a * z : 𝓞 F) : F) ≤ finrank ℚ F * (2 * G) + 2 ^ a₃ * w439279 * w527224 := by
    rw [← hz]
    have e1 : ((x' - v080867 w589363 cf : 𝓞 F) : F) =
        (x' : F) + ((-1 : ℤ) : F) * ((v080867 w589363 cf : 𝓞 F) : F) := by
      push_cast; ring
    rw [e1]
    refine (house_add_le _ _).trans (add_le_add w818794 ?_)
    refine (house_mul_le _ _).trans ?_
    rw [house_intCast]
    simpa using w735866
  set w891617 := w654880 * (1 + (finrank ℚ F * (2 * G) + 2 ^ a₃ * w439279 * w527224)) with w207323
  have w725074 : ∀ i J, |(ci i J : ℝ)| ≤ w891617 := fun i J =>
    (hci i J).trans (mul_le_mul_of_nonneg_left (by linarith) w670538)
  have w253303 : 0 ≤ w891617 := (abs_nonneg _).trans (w725074 ⟨0, Module.finrank_pos⟩ ∅)
  have w038371 : x' = v080867 w589363 cf + (∑ i, v080867 w109547 (ci i) * v080867 sc (c i) + a * z₁) := by
    rw [← hz₁, ← hz]; ring
  have w857782 : ((v080867 w589363 cf : 𝓞 F) : F) = ∑ J, (cf J : F) * ((w733528 s ∅ (J.map e₃) : 𝓞 F) : F) := by
    rw [w795500]
    simp_rw [w059988 s w589363 e₃ w513788]
  have w944431 : ((∑ i, v080867 w109547 (ci i) * v080867 sc (c i) : 𝓞 F) : F) =
      ∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
        ((ci k.1 k.2.1 * c k.1 k.2.2 : ℤ) : F) *
            ((w733528 s ∅ (k.2.1.map e₄ ∪ k.2.2.map e₁) : 𝓞 F) : F) := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_sum]
    simp only [map_mul, ← RingOfIntegers.coe_eq_algebraMap, Int.cast_mul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, w795500, w795500, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
    have hd : Disjoint (J.map e₄) (J'.map e₁) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_map]
      rintro _ ⟨j, _, rfl⟩ ⟨j', _, hj'⟩
      exact hdisj j' j hj'
    rw [w187770 s hd, w059988 s w109547 e₄ w125434, w059988 s sc e₁ w505505]
    ring
  obtain ⟨w894543, w078760⟩ := hδ z₁
  simp only [id] at w078760
  have w926895 := w483094 s h ξ η hξ cf (fun J => J.map e₃)
  have E2 := w483094 s h ξ η hξ (fun k :
      Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁) =>
    ci k.1 k.2.1 * c k.1 k.2.2) (fun k => k.2.1.map e₄ ∪ k.2.2.map e₁)
  rw [← w857782] at w926895
  rw [← w944431] at E2
  have w209888 : |((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ)| ≤
      finrank ℚ F * ε * w654880 := by
    refine (w637302 _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((house_mul_le _ _).trans ?_) (Nat.cast_nonneg _)
    exact mul_le_mul w797538 w405674 (house_nonneg _) ((house_nonneg _).trans w797538)
  have hS1 : ∑ J, |(cf J : ℝ)| ≤ 2 ^ a₃ * w439279 := by
    calc ∑ J, |(cf J : ℝ)| ≤ ∑ _J : Finset (Fin a₃), w439279 := Finset.sum_le_sum fun J _ => hcf J
      _ = 2 ^ a₃ * w439279 := by simp [Finset.card_univ]
  have hS2 : ∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
      |((ci k.1 k.2.1 * c k.1 k.2.2 : ℤ) : ℝ)| ≤ finrank ℚ F * 2 ^ a₄ * w891617 * 2 ^ a₁ * (2 * G) := by
    calc _ ≤ ∑ _k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁), w891617 * (2 * G) := by
          refine Finset.sum_le_sum fun k _ => ?_
          push_cast
          rw [abs_mul]
          exact mul_le_mul (w725074 _ _) (hc _ _) (abs_nonneg _) w253303
      _ = _ := by simp [Finset.card_univ]; ring
  have w046262 : ((Algebra.trace ℚ F (h * (x' : F)) : ℚ) : ℝ) =
      ((Algebra.trace ℚ F (h * ((v080867 w589363 cf : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((Algebra.trace ℚ F (h * ((∑ i, v080867 w109547 (ci i) * v080867 sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) +
      (((Algebra.trace ℚ F (δ * (z₁ : F)) : ℚ) : ℝ) +
        ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ)) := by
    rw [w038371]
    push_cast
    rw [← Rat.cast_add, ← Rat.cast_add, ← Rat.cast_add, ← map_add, ← map_add, ← map_add]
    congr 2
    ring
  refine ⟨(∑ i, ⌊q i⌋ * n i) + (∑ J, cf J * ξ (J.map e₃)) +
    (∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
      ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁)) + w894543, ?_⟩
  rw [w637911, w046262, w078760]
  have eq : ((∑ i, ⌊q i⌋ * n i : ℤ) : ℝ) +
      (((Algebra.trace ℚ F (h * ((v080867 w589363 cf : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((Algebra.trace ℚ F (h * ((∑ i, v080867 w109547 (ci i) * v080867 sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((((w894543 : ℤ) : ℚ) : ℝ) + ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ))) -
      ((((∑ i, ⌊q i⌋ * n i) + (∑ J, cf J * ξ (J.map e₃)) +
        (∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
          ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁)) + w894543 : ℤ)) : ℝ) =
      (((Algebra.trace ℚ F (h * ((v080867 w589363 cf : 𝓞 F) : F)) : ℚ) : ℝ) -
        ((∑ J, cf J * ξ (J.map e₃) : ℤ) : ℝ)) +
      (((Algebra.trace ℚ F (h * ((∑ i, v080867 w109547 (ci i) * v080867 sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) -
        ((∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
          ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁) : ℤ) : ℝ)) +
      ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ) := by
    push_cast; ring
  rw [eq]
  refine (abs_add_three _ _ _).trans ?_
  have := mul_le_mul_of_nonneg_right hS1 hη
  have := mul_le_mul_of_nonneg_right hS2 hη
  linarith

end w439130.w906888.w434035

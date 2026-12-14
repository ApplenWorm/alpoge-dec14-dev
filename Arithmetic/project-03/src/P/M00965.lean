module
public import P.M67458

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606

open Real Complex Matrix

private lemma w893378 {n : ℕ} {x : Fin n → ℂ} (hx : w069693 x) :
    ∃ α : Fin n → ℝ, ∀ j, x j = Complex.exp (((2 * π * α j : ℝ) : ℂ) * I) := by
  refine ⟨fun j => Complex.arg (x j) / (2 * π), fun j => ?_⟩
  have h2 : (2 * π * (Complex.arg (x j) / (2 * π)) : ℝ) = Complex.arg (x j) := by
    field_simp
  rw [h2]
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (x j), hx j]
  simp

private lemma w525508 {n : ℕ} (t : Fin n → ℝ) (c : Fin n → ℤ) :
    ∏ j, Complex.exp (((2 * π * t j : ℝ) : ℂ) * I) ^ c j =
      Complex.exp (((2 * π * ∑ j, (c j : ℝ) * t j : ℝ) : ℂ) * I) := by
  simp_rw [← Complex.exp_int_mul, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma w971822 {t : ℝ}
    (h : Complex.exp (((2 * π * t : ℝ) : ℂ) * I) = 1) : ∃ z : ℤ, t = z := by
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨z, ?_⟩
  have w713276 : (2 * (π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have : (t : ℂ) = z := by
    apply mul_right_cancel₀ w713276
    push_cast at hz
    linear_combination hz
  exact_mod_cast this

private lemma w335348 (t : ℝ) (z : ℤ) :
    Complex.exp (((2 * π * (t - z) : ℝ) : ℂ) * I) = Complex.exp (((2 * π * t : ℝ) : ℂ) * I) := by
  have : (((2 * π * (t - z) : ℝ) : ℂ) * I) = ((2 * π * t : ℝ) : ℂ) * I - z * (2 * π * I) := by
    push_cast; ring
  rw [this, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

private lemma w661302 {n : ℕ} (θ : Fin n → ℝ) (L : Submodule ℤ (Fin n → ℤ))
    (w577065 : ∀ (q : ℤ) (c : Fin n → ℤ), q ≠ 0 → q • c ∈ L → c ∈ L)
    (hint : ∀ c ∈ L, ∃ z : ℤ, ∑ j, (c j : ℝ) * θ j = z) :
    ∃ m : Fin n → ℤ, ∀ c ∈ L, ∑ j, (c j : ℝ) * (θ j - m j) = 0 := by
  classical
  have : Module.IsTorsionFree ℤ ((Fin n → ℤ) ⧸ L) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro q x hx
    induction x using Submodule.Quotient.induction_on with
    | H c =>
      by_cases hq : q = 0
      · exact Or.inl hq
      · right
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hx
        exact (Submodule.Quotient.mk_eq_zero L).2 (w577065 q c hq hx)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property L.mkQ LinearMap.id L.mkQ_surjective
  set P : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) := LinearMap.id - s ∘ₗ L.mkQ with w799076
  have hPL : ∀ v, P v ∈ L := by
    intro v
    have h1 := LinearMap.congr_fun hs (L.mkQ v)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq] at h1
    rw [← Submodule.Quotient.mk_eq_zero]
    simp only [w799076, LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.coe_comp,
      Function.comp_apply, Submodule.Quotient.mk_sub]
    rw [show (Submodule.Quotient.mk (s (L.mkQ v)) : (Fin n → ℤ) ⧸ L) = L.mkQ (s (L.mkQ v)) from rfl,
      h1]
    simp
  have hPc : ∀ c ∈ L, P c = c := by
    intro c hc
    have : L.mkQ c = 0 := (Submodule.Quotient.mk_eq_zero L).2 hc
    simp [w799076, this]
  choose m hm using fun j : Fin n => hint _ (hPL (fun k => if j = k then 1 else 0))
  refine ⟨m, fun c hc => ?_⟩
  have w354342 : c = ∑ j, c j • P (fun k => if j = k then 1 else 0) := by
    conv_lhs => rw [← hPc c hc, LinearMap.pi_apply_eq_sum_univ P c]
  simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  simp_rw [← hm]
  conv_lhs => rw [w354342]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

private def w633343 {r n ρ : ℕ} (b : Fin r → Fin n → ℤ) (f : Fin ρ → Fin r)
    (g : Fin (ρ + 1) → Fin n) (j : Fin n) : ℤ :=
  ∑ t, if g t = j then (-1) ^ (t : ℕ) * ((Matrix.of b).submatrix f (g ∘ t.succAbove)).det else 0

private lemma w125471 {r n ρ : ℕ} (b : Fin r → Fin n → ℤ) (f : Fin ρ → Fin r)
    (g : Fin (ρ + 1) → Fin n) (i : Fin r) :
    ∑ j, b i j * w633343 b f g j = ((Matrix.of b).submatrix (Fin.cons i f) g).det := by
  classical
  rw [Matrix.det_succ_row_zero]
  simp only [w633343, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true, Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_zero,
    Matrix.submatrix_submatrix]
  have : (Fin.cons i f : Fin (ρ + 1) → Fin r) ∘ Fin.succ = f := by
    funext k; simp
  rw [this]
  ring

private lemma w002053 {r n ρ β : ℕ} (b : Fin r → Fin n → ℤ)
    (hb : ∀ i j, |b i j| ≤ β) (f : Fin ρ → Fin r) (g : Fin ρ → Fin n) :
    |((Matrix.of b).submatrix f g).det| ≤ ρ.factorial * (β : ℤ) ^ ρ := by
  have := Matrix.det_le (A := (Matrix.of b).submatrix f g) (abv := AbsoluteValue.abs)
    (x := (β : ℤ)) (fun i j => hb (f i) (g j))
  simpa [Fintype.card_fin, nsmul_eq_mul] using this

private lemma w027073 {r n ρ β : ℕ} (b : Fin r → Fin n → ℤ)
    (hb : ∀ i j, |b i j| ≤ β) (f : Fin ρ → Fin r) {g : Fin (ρ + 1) → Fin n}
    (hg : Function.Injective g) (j : Fin n) :
    |w633343 b f g j| ≤ ρ.factorial * (β : ℤ) ^ ρ := by
  classical
  have hpos : (0 : ℤ) ≤ ρ.factorial * (β : ℤ) ^ ρ := by positivity
  by_cases hj : ∃ t, g t = j
  · obtain ⟨t, rfl⟩ := hj
    unfold w633343
    rw [Finset.sum_eq_single t (fun t' _ ht' => by rw [ite_eq_right (fun h => ht' (hg h))])
      (by simp)]
    rw [ite_eq_left rfl, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact w002053 b hb f _
  · have : w633343 b f g j = 0 := by
      unfold w633343
      exact Finset.sum_eq_zero fun t _ => ite_eq_right fun h => hj ⟨t, h⟩
    rw [this, abs_zero]
    exact hpos

private lemma w042029 {r n β : ℕ} (b : Fin r → Fin n → ℤ)
    (hb : ∀ i j, |b i j| ≤ β) :
    ∃ B : Fin n → Fin n → ℤ, (∀ j k, |B j k| ≤ w684701 n β) ∧
      (∀ i k, ∑ j, b i j * B j k = 0) ∧
      ∀ θ : Fin n → ℝ, (∀ i, ∑ j, (b i j : ℝ) * θ j = 0) →
        ∃ φ : Fin n → ℝ, ∀ j, ∑ k, (B j k : ℝ) * φ k = θ j := by
  classical
  set P : ℕ → Prop := fun m => ∃ (f : Fin m → Fin r) (g : Fin m → Fin n),
    ((Matrix.of b).submatrix f g).det ≠ 0 with w799076
  set ρ := Nat.findGreatest P n with w782590
  have hP0 : P 0 := ⟨Fin.elim0, Fin.elim0, by simp⟩
  have hρ : P ρ := Nat.findGreatest_spec (Nat.zero_le n) hP0
  have w974173 : ρ ≤ n := Nat.findGreatest_le n
  have hmax : ∀ (f : Fin (ρ + 1) → Fin r) (g : Fin (ρ + 1) → Fin n),
      ((Matrix.of b).submatrix f g).det = 0 := by
    intro f g
    by_contra w713276
    by_cases hle : ρ + 1 ≤ n
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self ρ) hle ⟨f, g, w713276⟩
    · obtain ⟨t₁, t₂, hne', heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp; omega)
      exact w713276 (Matrix.det_zero_of_column_eq hne' fun k => by simp [heq])
  obtain ⟨f₀, g₀, hd⟩ := hρ
  have hg₀ : Function.Injective g₀ := by
    intro t₁ t₂ heq
    by_contra hne'
    exact hd (Matrix.det_zero_of_column_eq hne' fun k => by simp [heq])
  set d := ((Matrix.of b).submatrix f₀ g₀).det with w257869
  set B : Fin n → Fin n → ℤ := fun j k =>
    if k ∈ Set.range g₀ then 0 else w633343 b f₀ (Fin.cons k g₀) j with w332491
  have w118788 : ∀ i k, ∑ j, b i j * B j k = 0 := by
    intro i k
    by_cases hk : k ∈ Set.range g₀
    · simp only [w332491, hk, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    · simp only [w332491, hk, ↓reduceIte]
      rw [w125471]
      exact hmax _ _
  have hdiag : ∀ k j, k ∉ Set.range g₀ → j ∉ Set.range g₀ →
      B j k = if j = k then d else 0 := by
    intro k j hk hj
    simp only [w332491, ite_eq_right hk, w633343]
    rw [Finset.sum_eq_single (0 : Fin (ρ + 1))]
    · simp only [Fin.cons_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
      by_cases hjk : j = k
      · subst hjk
        rw [ite_eq_left rfl, ite_eq_left rfl, w257869]
        congr 2
      · rw [ite_eq_right (Ne.symm hjk), ite_eq_right hjk]
    · intro t _ ht
      obtain ⟨t', rfl⟩ := Fin.exists_succ_eq.2 ht
      rw [ite_eq_right]
      simp only [Fin.cons_succ]
      exact fun h => hj ⟨t', h⟩
    · simp
  refine ⟨B, ?_, w118788, ?_⟩
  · intro j k
    by_cases hk : k ∈ Set.range g₀
    · simp only [w332491, ite_eq_left hk, abs_zero]
      positivity
    · simp only [w332491, ite_eq_right hk]
      have hinj : Function.Injective (Fin.cons k g₀ : Fin (ρ + 1) → Fin n) :=
        Fin.cons_injective_iff.2 ⟨hk, hg₀⟩
      refine (w027073 b hb f₀ hinj j).trans ?_
      have h1 : ρ.factorial * β ^ ρ ≤ n.factorial * (β + 1) ^ n :=
        Nat.mul_le_mul (Nat.factorial_le w974173)
          ((Nat.pow_le_pow_left (Nat.le_succ β) ρ).trans
            (Nat.pow_le_pow_right (Nat.succ_pos β) w974173))
      unfold w684701
      exact_mod_cast h1
  · intro θ hθ
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    set φ : Fin n → ℝ := fun k => if k ∈ Set.range g₀ then 0 else θ k / d with w121837
    refine ⟨φ, ?_⟩
    set u : Fin n → ℝ := fun j => θ j - ∑ k, (B j k : ℝ) * φ k with w657862
    have w853547 : ∀ j, j ∉ Set.range g₀ → u j = 0 := by
      intro j hj
      simp only [w657862, sub_eq_zero]
      rw [Finset.sum_eq_single j]
      · rw [hdiag j j hj hj, ite_eq_left rfl, w121837]
        simp only [ite_eq_right hj]
        field_simp
      · intro k _ hkj
        by_cases hk : k ∈ Set.range g₀
        · simp only [w121837, hk, ↓reduceIte, mul_zero]
        · rw [hdiag k j hk hj, ite_eq_right (Ne.symm hkj)]
          simp
      · simp
    have w646889 : ∀ i, ∑ j, (b i j : ℝ) * u j = 0 := by
      intro i
      simp only [w657862, mul_sub, Finset.sum_sub_distrib, hθ i, zero_sub, neg_eq_zero,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have h := congrArg (Int.cast : ℤ → ℝ) (w118788 i k)
      push_cast at h
      calc ∑ j, (b i j : ℝ) * ((B j k : ℝ) * φ k) = (∑ j, (b i j : ℝ) * B j k) * φ k := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
        _ = 0 := by rw [h, zero_mul]
    have w317217 : ((Matrix.of b).submatrix f₀ g₀).map (Int.cast : ℤ → ℝ) *ᵥ (u ∘ g₀) = 0 := by
      funext i
      have h := w646889 (f₀ i)
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g₀))
        (fun j _ hj => by
          rw [w853547 j (fun ⟨t, ht⟩ => hj (Finset.mem_image.2 ⟨t, Finset.mem_univ _, ht⟩)),
            mul_zero]),
        Finset.sum_image (fun t₁ _ t₂ _ h => hg₀ h)] at h
      simpa [Matrix.mulVec, dotProduct] using h
    have w557112 : (((Matrix.of b).submatrix f₀ g₀).map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
      rw [← Int.cast_det]
      exact hdR
    have hu0 := Matrix.eq_zero_of_mulVec_eq_zero w557112 w317217
    have hu : ∀ j, u j = 0 := by
      intro j
      by_cases hj : j ∈ Set.range g₀
      · obtain ⟨t, rfl⟩ := hj
        exact congrFun hu0 t
      · exact w853547 j hj
    intro j
    have := hu j
    simp only [w657862, sub_eq_zero] at this
    exact this.symm

theorem w636651 : w688536 := by
  intro n ν hν r β b hb hrel
  classical
  obtain ⟨θ, hθ⟩ := w893378 hν
  set S := Submodule.span ℤ (Set.range b) with w677583
  let L : Submodule ℤ (Fin n → ℤ) :=
    { carrier := {c | ∃ q : ℤ, q ≠ 0 ∧ q • c ∈ S}
      add_mem' := by
        rintro c₁ c₂ ⟨q₁, hq₁, h₁⟩ ⟨q₂, hq₂, h₂⟩
        refine ⟨q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
        have e : (q₁ * q₂) • (c₁ + c₂) = q₂ • (q₁ • c₁) + q₁ • (q₂ • c₂) := by
          rw [smul_add, smul_smul, smul_smul, mul_comm q₂ q₁]
        rw [e]
        exact S.add_mem (S.smul_mem _ h₁) (S.smul_mem _ h₂)
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      smul_mem' := by
        rintro a c ⟨q, hq, h⟩
        refine ⟨q, hq, ?_⟩
        rw [smul_comm]
        exact S.smul_mem a h }
  have hL : ∀ c, c ∈ L ↔ w337575 ν c = 1 := fun c => (hrel c).symm
  have hmono : ∀ c, w337575 ν c =
      Complex.exp (((2 * π * ∑ j, (c j : ℝ) * θ j : ℝ) : ℂ) * I) := by
    intro c
    simp only [w337575]
    simp_rw [hθ]
    exact w525508 θ c
  have w577065 : ∀ (q : ℤ) (c : Fin n → ℤ), q ≠ 0 → q • c ∈ L → c ∈ L := by
    rintro q c hq ⟨q', hq', h⟩
    exact ⟨q' * q, mul_ne_zero hq' hq, by rwa [mul_smul]⟩
  have hint : ∀ c ∈ L, ∃ z : ℤ, ∑ j, (c j : ℝ) * θ j = z := by
    intro c hc
    have h := (hL c).1 hc
    rw [hmono] at h
    exact w971822 h
  obtain ⟨m, hm⟩ := w661302 θ L w577065 hint
  have hbL : ∀ i, b i ∈ L := fun i =>
    ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span ⟨i, rfl⟩⟩
  obtain ⟨B, w287275, w740625, w477261⟩ := w042029 b hb
  obtain ⟨φ, hφ⟩ := w477261 (fun j => θ j - m j) (fun i => hm (b i) (hbL i))
  refine ⟨n, B, fun k => Complex.exp (((2 * π * φ k : ℝ) : ℂ) * I),
    le_rfl, fun k => Complex.norm_exp_ofReal_mul_I _, w287275, ?_, ?_⟩
  · intro j
    simp only [w337575]
    rw [w525508 φ (B j), hφ j, w335348, hθ j]
  · intro x hx c hc
    obtain ⟨α, hα⟩ := w893378 hx
    obtain ⟨q, hq, w569101⟩ := (hrel c).1 hc
    have w579418 : ∀ k, ∑ j, B j k * c j = 0 := by
      intro k
      have key : ∀ v ∈ S, ∑ j, B j k * v j = 0 := by
        intro v w573381
        induction w573381 using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨i, rfl⟩ := hw
          rw [← w740625 i k]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        | zero => simp
        | add w₁ w₂ _ _ h₁ h₂ =>
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h₁, h₂, add_zero]
        | smul a w _ h =>
          simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm (B _ k) a, ← Finset.mul_sum, h,
            mul_zero]
      have h := key _ w569101
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm (B _ k) q, ← Finset.mul_sum] at h
      exact (mul_eq_zero.1 h).resolve_left hq
    have w660186 : ∀ j, ∏ k, x k ^ B j k =
        Complex.exp (((2 * π * ∑ k, (B j k : ℝ) * α k : ℝ) : ℂ) * I) := by
      intro j
      simp_rw [hα]
      exact w525508 α (B j)
    have hs : ∑ j, (c j : ℝ) * ∑ k, (B j k : ℝ) * α k = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have h := congrArg (Int.cast : ℤ → ℝ) (w579418 k)
      push_cast at h
      calc ∑ j, (c j : ℝ) * ((B j k : ℝ) * α k) = (∑ j, (B j k : ℝ) * c j) * α k := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [h, zero_mul]
    simp only [w337575]
    simp_rw [w660186]
    have h := w525508 (fun j => ∑ k, (B j k : ℝ) * α k) c
    rw [h, hs]
    simp

end w439130.v447140.v804606

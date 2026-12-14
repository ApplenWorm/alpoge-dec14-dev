import P.M37351
import P.M31616

section

open w403962.w732699
namespace w595962

open Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def v615937 (Ω : Matrix ν ν ℂ) (A : Option ν → w340506 ν) : ℂ :=
  (of fun i j => w767398 Ω (A i) j).det

def v154270 (n : ℕ) (a a' : w340506 ν) : Prop := ∃ l, a - a' = v422919 n l

noncomputable def w452761 (i : ν) (Ω : Matrix ν ν ℂ) : Matrix ν ν ℂ := of fun j k =>
  if j = i then (if k = i then -1 else Ω i k) / Ω i i else if k = i then Ω j i / Ω i i
  else Ω j k - Ω j i * Ω i k / Ω i i

inductive v155653 : Matrix ν ν ℂ → Matrix ν ν ℂ → Prop
  | translate (Ω : Matrix ν ν ℂ) (S : Matrix ν ν ℤ) (hS : S.IsSymm) : v155653 Ω (Ω + S.map (↑))
  | rotate (Ω : Matrix ν ν ℂ) (U : Matrix ν ν ℤ) (hU : IsUnit U.det) :
      v155653 Ω ((U.map (↑))ᵀ * Ω * U.map (↑))
  | invert (Ω : Matrix ν ν ℂ) (i : ν) : v155653 Ω (w452761 i Ω)

structure w618230 (ν : Type) where
  map : w340506 ν ≃ w340506 ν
  phase : w340506 ν → ℂ
  w819990 : ∀ n a a', v154270 n (map a) (map a') ↔ v154270 n a a'
  map_zero : v154270 2 (map 0) 0
  w814037 : ∀ a, ‖phase a‖ = 1
  w033751 : ∀ M l, Even M → phase (v422919 M l) ^ (4 * M) = 1

def w618230.w891620 (γ : w618230 ν) (Ω Ω' : Matrix ν ν ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧
  (∀ a, w498431 Ω a = c * γ.phase a * w498431 Ω' (γ.map a)) ∧ ∀ A, v615937 Ω A ^ 4 =
    (c ^ (Fintype.card ν + 3) * (∏ i, γ.phase (A i)) * v615937 Ω' fun i => γ.map (A i)) ^ 4

def w618230.v223920 (γ : w618230 ν) : Prop :=
  (∀ Ω, w021954 Ω → ∃ Ω', w021954 Ω' ∧ γ.w891620 Ω Ω') ∧ ∀ Ω', w021954 Ω' →
    ∃ Ω, w021954 Ω ∧ γ.w891620 Ω Ω'

def w034953 (ε : ℝ) (Ω : Matrix ν ν ℂ) : Prop :=
  ∀ x : ν → ℝ, ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ Ω.map Complex.im *ᵥ x

noncomputable def v348260 (M : ℕ) (ξ : Sym2 ν → ℂ) : Matrix ν ν ℂ :=
  of fun i j => M ^ 2 * (ξ s(i, j) + if i = j then 2 * ξ s(i, i) + ∑ k, ξ s(i, k) else 0)

structure w769579 (N R : ℕ) (F : Set (Matrix ν ν ℂ)) : Prop where
  w499241 : ∀ Ω ∈ F, w021954 Ω
  reduce : ∀ Ω, w021954 Ω → ∃ Ω' ∈ F, Relation.ReflTransGen v155653 Ω Ω'
  w258963 : ∀ Ω ∈ F, w034953 (2 / R) Ω
  compact : ∀ r : ℝ, ∃ K, IsCompact K ∧ (∀ Ω ∈ K, w021954 Ω) ∧ ∀ Ω ∈ F, Ω.trace.im ≤ r →
    Ω ∈ K
  null : ∀ Ω ∈ F, ∃ b : v892385 ν N, 1 / 2 ≤ ‖w498431 Ω (w680086 b)‖
  decay : ∃ c C s t : ℝ, 0 < c ∧ 4 ^ Fintype.card ν * s < t ∧ ∀ Ω ∈ F,
    (∀ a, ∃ I : Option ν → v892385 ν N, c * Real.exp (-s * Ω.trace.im) ≤ ‖v615937 Ω fun i =>
      a + w680086 (I i)‖) ∧
      ∃ q, v154270 4 q 0 ∧ ∀ a, v154270 2 a q → ‖w498431 Ω a‖ ≤ C * Real.exp (-t * Ω.trace.im)
  w808836 : ∀ Ω ∈ F, ∀ (c : ℂ) (Z : Matrix ν ν ℂ), Z.IsSymm →
    (∀ b : v892385 ν N, HasDerivAt (fun t : ℂ => w498431 (Ω + t • Z) (w680086 b))
      (c * w498431 Ω (w680086 b)) 0) → Z = 0

end

def w824741 : Prop :=
  ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), w021954 Ω → ∀ a,
  w767398 Ω a none = w498431 Ω a ∧
  ∀ m j, w767398 Ω (a + w099752 m) j = w244397 (w040172 a (w099752 m) +
    (m.1 ⬝ᵥ m.2 : ℤ)) * w767398 Ω a j

def w038650 : Prop :=
  ∀ (g : ℕ) (Ω Ω' : Matrix (Fin g) (Fin g) ℂ), w021954 Ω → Relation.ReflTransGen v155653 Ω Ω' →
  ∃ γ : w618230 (Fin g), γ.v223920 ∧ γ.w891620 Ω Ω'

def w775907 : Prop :=
  ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), w021954 Ω → ∀ q, ∃ a, v154270 2 a q ∧
  w498431 Ω a ≠ 0

def v760493 : Prop := ∃ N R : ℕ → ℕ, Computable N ∧ Computable R ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ R g ≠ 0 ∧ ∃ F : Set (Matrix (Fin g) (Fin g) ℂ), w769579 (N g) (R g) F

def w449432 : Prop := ∀ (g R : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), R ≠ 0 → w034953 (1 / R) Ω →
  ∀ a j, ‖w767398 Ω a j‖ ≤ (10 * R) ^ (g + 1)

def w735769 : Prop := ∀ (g M : ℕ) (b : v892385 (Fin g) M) (j : Option (Fin g)),
  w277889.w787938 {ξ | w021954 (v348260 M ξ)} (2 * g + 2) fun ξ =>
    j.elim 1 (fun _ => (M : ℂ)) * w767398 (v348260 M ξ) (w680086 b) j

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix

variable {g M : ℕ} {ξ : Sym2 (Fin g) → ℂ}

theorem w945310 (ξ v : Sym2 (Fin g) → ℂ) (t : ℂ) :
    v348260 M (ξ + t • v) = v348260 M ξ + t • v348260 M v := by
  ext i j
  simp only [v348260, of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  split_ifs <;> ring

theorem w587005 (ξ : Sym2 (Fin g) → ℂ) : (v348260 M ξ).IsSymm := by
  refine IsSymm.ext fun i j => ?_
  by_cases h : i = j
  · rw [h]
  · simp only [v348260, of_apply, ite_eq_right h, ite_eq_right (Ne.symm h), Sym2.eq_swap (a := j)]

private noncomputable def w015376 (g M : ℕ) :
    (Sym2 (Fin g) → ℂ) →ₗ[ℂ] Matrix (Fin g) (Fin g) ℂ where
  toFun := v348260 M
  map_add' ξ v := by simpa using w945310 ξ v 1
  map_smul' t v := by
    have h0 : v348260 M (0 : Sym2 (Fin g) → ℂ) = 0 := by
      ext i j
      simp [v348260]
    simpa [h0] using w945310 (M := M) 0 v t

private theorem w348450 :
    w021954 (v348260 M ξ) ↔ ∀ x : Fin g → ℝ, x ≠ 0 →
      0 < x ⬝ᵥ (v348260 M ξ).map Complex.im *ᵥ x := by
  refine ⟨fun h x hx => by simpa using h.2.dotProduct_mulVec_pos hx, fun h => ⟨w587005 ξ, ?_⟩⟩
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => by simpa using h x hx
  exact isHermitian_iff_isSymm.2 ((w587005 ξ).map _)

private theorem w341476 (t : ℂ) (x : Fin g → ℝ) :
    x ⬝ᵥ (v348260 M fun j => ξ j + t).map Complex.im *ᵥ x = x ⬝ᵥ (v348260 M ξ).map Complex.im *ᵥ x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 2) * (x ⬝ᵥ x))) := by
  have e : (v348260 M fun j => ξ j + t).map Complex.im = (v348260 M ξ).map Complex.im +
      (t.im * M ^ 2) • (of (fun _ _ => 1) + ((g : ℝ) + 2) • (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    ext i j
    simp only [v348260, map_apply, of_apply, Matrix.add_apply, Matrix.smul_apply, one_apply,
      smul_eq_mul, hM,
      Complex.im_ofReal_mul, Finset.sum_add_distrib]
    split_ifs
    · simp
      ring
    · simp
      ring
  have e1 : x ⬝ᵥ (of fun _ _ => (1 : ℝ)) *ᵥ x = (∑ i, x i) ^ 2 := by
    simp [dotProduct, mulVec, sq, Finset.sum_mul]
  rw [e, add_mulVec, smul_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul,
    dotProduct_add, dotProduct_smul, e1]
  simp only [smul_eq_mul]
  ring

theorem w526190 (hM : M ≠ 0) (h : v348260 M ξ = 0) : ξ = 0 := by
  have hM' : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have h1 : ∀ i j, i ≠ j → ξ s(i, j) = 0 := fun i j hij => by
    simpa [v348260, hij, hM] using congrFun (congrFun h i) j
  funext e
  induction e using Sym2.ind with
  | h i j =>
    by_cases hij : i = j
    · subst hij
      have h2 := congrFun (congrFun h i) i
      simp only [v348260, of_apply, ite_true, Matrix.zero_apply] at h2
      rw [Finset.sum_eq_single i (fun k _ hk => h1 i k hk.symm) (by simp)] at h2
      have h3 := (mul_eq_zero.1 h2).resolve_left hM'
      rw [Pi.zero_apply]
      linear_combination h3 / 4
    · exact h1 i j hij

theorem w615091 (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Ω.IsSymm) :
    ∃ ξ, v348260 M ξ = Ω := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  refine ⟨Sym2.lift ⟨fun i j => (if i = j then (Ω i i - ∑ k ∈ Finset.univ.erase i,
    Ω i k) / 4 else Ω i j) / M ^ 2,
    fun i j => ?_⟩, ?_⟩
  · by_cases hij : i = j
    · rw [hij]
    · simp only [ite_eq_right hij, ite_eq_right (Ne.symm hij), h.apply i j]
  · ext i j
    simp only [v348260, of_apply, Sym2.lift_mk]
    by_cases hij : i = j
    · subst hij
      have e : ∑ k ∈ Finset.univ.erase i,
          (if i = k then (Ω i i - ∑ k ∈ Finset.univ.erase i, Ω i k) / 4 else Ω i k) / (M : ℂ) ^ 2 =
          (∑ k ∈ Finset.univ.erase i, Ω i k) / M ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_right (Finset.ne_of_mem_erase hk).symm]
      rw [← Finset.add_sum_erase Finset.univ (fun k => (if i = k then _ else Ω i k) / (M : ℂ) ^ 2)
        (Finset.mem_univ i), e]
      simp only [ite_true]
      field_simp
      ring
    · simp only [ite_eq_right hij]
      field_simp
      ring

theorem w187598 : IsOpen {ξ : Sym2 (Fin g) → ℂ | w021954 (v348260 M ξ)} := by
  refine isOpen_iff_eventually.2 fun ξ h => ?_
  have hc : Continuous fun z : (Sym2 (Fin g) → ℂ) × (Fin g → ℝ) =>
    z.2 ⬝ᵥ (v348260 M z.1).map Complex.im *ᵥ z.2 := by
    have h1 : Continuous fun z : (Sym2 (Fin g) → ℂ) × (Fin g → ℝ) => v348260 M z.1 :=
      (w015376 g M).continuous_of_finiteDimensional.comp continuous_fst
    exact continuous_snd.dotProduct ((h1.matrix_map Complex.continuous_im).matrix_mulVec
      continuous_snd)
  have h2 := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := ξ)
    (P := fun η x => 0 < x ⬝ᵥ (v348260 M η).map Complex.im *ᵥ x) fun x hx =>
      hc.continuousAt.eventually (lt_mem_nhds (w348450.1 h x (by rintro rfl; simp at hx)))
  filter_upwards [h2] with η hη
  refine w348450.2 fun x hx => ?_
  have w575353 : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
  have h3 := hη (‖x‖⁻¹ • x) (by simp [norm_smul, hx])
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h3
  exact (mul_pos_iff_of_pos_left w575353).1 ((mul_pos_iff_of_pos_left w575353).1 h3)

theorem w487032 :
    IsPreconnected {ξ : Sym2 (Fin g) → ℂ | w021954 (v348260 M ξ)} := by
  refine Convex.isPreconnected fun ξ hξ η hη a b ha hb hab => w348450.2 fun x hx => ?_
  have e : (v348260 M (a • ξ + b • η)).map Complex.im =
      a • (v348260 M ξ).map Complex.im + b • (v348260 M η).map Complex.im := by
    have e1 : v348260 M (a • ξ + b • η) = (a : ℂ) • v348260 M ξ + (b : ℂ) • v348260 M η := by
      have := (w015376 g M).map_add ((a : ℂ) • ξ) ((b : ℂ) • η)
      rwa [map_smul, map_smul] at this
    rw [e1]
    ext i j
    simp
  rw [e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
  exact (convex_Ioi (0 : ℝ)) (w348450.1 hξ x hx) (w348450.1 hη x hx) ha hb hab

theorem w118076 (hM : M ≠ 0) {K : Set (Matrix (Fin g) (Fin g) ℂ)}
    (hK : IsCompact K) :
    IsCompact {ξ : Sym2 (Fin g) → ℂ | v348260 M ξ ∈ K} := by
  exact ((w015376 g M).isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot'.2 fun _ h => w526190 hM h)).isCompact_preimage hK

theorem w048728 (h : w021954 (v348260 M ξ)) {t : ℂ} (ht : 0 ≤ t.im) :
    w021954 (v348260 M fun j => ξ j + t) := by
  refine w348450.2 fun x hx => ?_
  rw [w341476]
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact add_pos_of_pos_of_nonneg (w348450.1 h x hx) (by positivity)

theorem w034953.v458770 {ε : ℝ} (hε : 0 < ε) (h : w034953 ε (v348260 M ξ)) :
    w021954 (v348260 M ξ) := by
  refine w348450.2 fun x hx => lt_of_lt_of_le (mul_pos hε ?_) (h x)
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)

theorem w034953.shift {R B : ℕ} (hR : R ≠ 0) (hB : M ^ 2 * (2 * g + 2) * R ≤ B)
    (h : w034953 (2 / R) (v348260 M ξ))
    {t : ℂ} (ht : t.im = -1 / B) : w034953 (1 / R) (v348260 M fun j => ξ j + t) := by
  intro x
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 (Nat.pos_of_ne_zero hR)
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h2 : (∑ i, x i) ^ 2 ≤ g * (x ⬝ᵥ x) := by
    simpa [dotProduct, sq] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  have h3 : (M : ℝ) ^ 2 * (2 * g + 2) / B ≤ 1 / R := by
    rcases Nat.eq_zero_or_pos B with rfl | h0
    · simp
    · rw [div_le_div_iff₀ (Nat.cast_pos.2 h0) hR', one_mul]
      exact_mod_cast hB
  have h4 : (M : ℝ) ^ 2 * ((∑ i, x i) ^ 2 + (g + 2) * (x ⬝ᵥ x)) / B ≤ 1 / R * (x ⬝ᵥ x) :=
    calc _ ≤ (M : ℝ) ^ 2 * ((2 * g + 2) * (x ⬝ᵥ x)) / B := by
          gcongr
          linarith
      _ = (M : ℝ) ^ 2 * (2 * g + 2) / B * (x ⬝ᵥ x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 h1
  rw [w341476, ht]
  have h5 := h x
  have e : (2 : ℝ) / R = 1 / R + 1 / R := by ring
  rw [e, add_mul] at h5
  rw [div_mul_eq_mul_div (-1 : ℝ), neg_one_mul, neg_div]
  linarith

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix

abbrev w315044 (g N M : ℕ) : Type :=
  v892385 (Fin g) M ⊕ v892385 (Fin g) M ⊕ (Option (Fin g) → v892385 (Fin g) N) × v892385
    (Fin g) M

variable {g : ℕ}

noncomputable def w618230.w733528 (γ : w618230 (Fin g)) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (a : w340506 (Fin g)) (j : Option (Fin g)) : ℂ :=
  γ.phase a * w767398 Ω (γ.map a) j

noncomputable def v220501 (N M : ℕ) (a : w340506 (Fin g)) (χ : v892385 (Fin g) 2 →
    v892385 (Fin g) M)
    (ρ : w340506 (Fin g) → Option (Fin g) → ℂ) : w315044 g N M → ℂ
  | .inl b => ρ (w680086 b) none ^ w561475 g
  | .inr (.inl b) =>
    (∏ c, ρ (w680086 (χ c)) none) ^ 4 * ρ
      (w680086 b) none ^ ((g + 2) * w183200 g + 1)
  | .inr (.inr (I, b)) =>
    (M ^ g * (of fun i j => w244397 (w040172 (w680086 (I i)) a) * ρ
      (a + w680086 (I i)) j).det) ^ w183200 g * ρ (w680086 b) none

def w134742 {M : ℕ} (χ : v892385 (Fin g) 2 → v892385 (Fin g) M) : Prop :=
  ∀ q : w340506 (Fin g), v154270 4 q 0 → ∃ c, v154270 2 (w680086 (χ c)) q

end w595962

end

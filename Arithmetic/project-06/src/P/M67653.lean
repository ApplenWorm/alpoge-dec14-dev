module
public import P.M67741
public import P.M39825
public import P.M29293
public import P.M17096
public import P.M22354
public import P.M78273
public import P.M93285

@[expose] public section

open w387988 UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace w461327.C
variable {σ : ℂ ≃+* ℂ} {P Q P' Q' : w196953} {X : w935529} {τ : ℍ}

theorem w004220 (P : w196953) : P.u ≠ 0 := fun h => w803799 P.τ (by rw [← P.w739387, h]; simp)

theorem v638593 (P : w196953) : w949631 P.τ = P.c₄ ^ 3 := by
  rw [← w091718.2.2.2.1, w383786, ← P.w739387, w196953.c₄, div_pow, ← pow_mul]

theorem w637692 (P : w196953) : P.c₄ ^ 3 - P.c₆ ^ 2 = 1728 := by
  have := w004220 P
  have h := P.w739387
  rw [w062041] at h
  rw [w196953.c₄, w196953.c₆]
  field_simp
  linear_combination -1728 * h

theorem w185914 {a b : ℂ} (r : a ^ 3 - b ^ 2 = 1728) (h : w949631 τ = a ^ 3) :
    ∃ P : w196953, P.τ = τ ∧ P.c₄ = a ∧ P.c₆ = b := by
  have D := w803799 τ
  rw [← w091718.2.2.2.1, w383786, div_eq_iff D] at h
  have h' : w325411 τ ^ 2 = b ^ 2 * w062041 τ := by
    linear_combination h + w062041 τ * r + 1728 * (show w062041 τ = _ from rfl : w062041 τ =
      (w235363 τ ^ 3 - w325411 τ ^ 2) / 1728)
  suffices ∃ u, w235363 τ = a * u ^ 2 ∧ w325411 τ = b * u ^ 3 by
    obtain ⟨u, e, e'⟩ := this
    have k : u ^ 6 = w062041 τ := by rw [w062041, e, e']; linear_combination -u ^ 6 / 1728 * r
    have := w004220 ⟨τ, u, k⟩
    exact ⟨⟨τ, u, k⟩, rfl, (div_eq_iff (pow_ne_zero _ this)).2 e, (div_eq_iff (pow_ne_zero _ this)).2 e'⟩
  by_cases a0 : a = 0
  · have w277002 : b ≠ 0 := fun w277002 => by simp [a0, w277002] at r
    obtain ⟨u, e⟩ := IsAlgClosed.exists_pow_nat_eq (w325411 τ / b) three_pos
    exact ⟨u, by simpa [a0] using h,           by rw [e]; field_simp⟩
  obtain ⟨u, e⟩ := IsAlgClosed.exists_pow_nat_eq (w235363 τ / a) two_pos
  rw [eq_div_iff a0] at e
  have k : w325411 τ ^ 2 = (b * u ^ 3) ^ 2 := mul_left_cancel₀ (pow_ne_zero 3 a0) (by
    rw [← e] at h; linear_combination a ^ 3 * h' - b ^ 2 * h)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 k with k | k
  · exact ⟨u, by linear_combination -e, k⟩
  · exact ⟨-u, by linear_combination -e, by linear_combination k⟩

theorem w935094 (h : σ (w949631 P.τ) = w949631 τ) : ∃ P' : w196953, P'.τ = τ ∧ σ P.c₄ = P'.c₄ ∧ σ P.c₆ = P'.c₆ := by
  obtain ⟨P', a, b, c⟩ := w185914 (a := σ P.c₄) (b := σ P.c₆) (τ := τ)
    (by rw [← map_pow, ← map_pow, ← map_sub, w637692, map_ofNat]) (by rw [← h, v638593, map_pow])
  exact ⟨P', a, b.symm, c.symm⟩

theorem w834290 (c : w192991 τ) {β : ℂ} (w564077 : β ≠ 0) (h₂ : β ^ 4 * (w177084 τ).g₂ = (w177084 τ).g₂)
    (h₃ : β ^ 6 * (w177084 τ).g₃ = (w177084 τ).g₃) : ∃ k : ℤ, β = k := by
  obtain ⟨L, m, a, b, -⟩ := w577245 (w177084 τ) w564077
  obtain ⟨X, h, e⟩ := w156962 (τ := τ) w564077 fun ω k =>
    (m ω).1 (by rwa [w006740 (a.trans h₂) (b.trans h₃)])
  obtain ⟨k, rfl⟩ := c X h
  exact ⟨k, by simpa [v749107, smul_mulVec] using e ![1, 0]⟩

theorem w427085 (c : w192991 P.τ) : P.c₄ ≠ 0 ∧ P.c₆ ≠ 0 := by
  have := w004220 P
  constructor <;> intro h
  · have g : (w177084 P.τ).g₂ = 0 := by simpa [w196953.c₄, w235363, this] using h
    obtain ⟨s, e⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) two_pos
    have w : ((1 + s) / 2) ^ 6 = 1 := by
      linear_combination (s ^ 4 + 6 * s ^ 3 + 12 * s ^ 2 + 2 * s - 21) / 64 * e
    obtain ⟨k, r⟩ := w834290 c (β := (1  + s) / 2) (fun z => by simp [z] at w) (by simp [g]) (by simp [w])
    have : ((2 * k - 1) ^ 2 : ℤ) = -3 := by
      have : ((2 * k - 1) ^ 2 : ℂ) = -3 := by rw [← r]; linear_combination e
      exact_mod_cast this
    nlinarith [sq_nonneg (2 * k - 1)]
  · have g : (w177084 P.τ).g₃ = 0 := by simpa [w196953.c₆, w325411, this] using h
    obtain ⟨k, r⟩ := w834290 c Complex.I_ne_zero (by simp) (by simp [g])
    simpa using congrArg Complex.im r

theorem w019407 (n₄ : P.c₄ ≠ 0) (w294147 : P.c₆ ≠ 0) (t : P.τ = Q.τ) (h₄ : P.c₄ = Q.c₄) (h₆ : P.c₆ = Q.c₆) : P = Q := by
  have a := w004220 P
  have b := w004220 Q
  obtain ⟨τ, u, d⟩ := P
  obtain ⟨τ', u', d'⟩ := Q
  subst t
  simp only [w196953.c₄, w196953.c₆, ne_eq, div_eq_zero_iff, not_or] at *
  obtain ⟨n₄, -⟩ := n₄
  obtain ⟨w294147, -⟩ := w294147
  field_simp at h₄ h₆
  obtain rfl : u = u' := mul_left_cancel₀ (pow_ne_zero 2 a) (by linear_combination u' * h₄ - h₆)
  rfl

theorem v484508 {R : Type} [CommRing R] {A B : Matrix (Fin 2) (Fin 2) R}
    (h : ∀ a, A *ᵥ a = B *ᵥ a ∨ A *ᵥ a = -(B *ᵥ a)) : A = B ∨ A = -B := by
  by_contra c
  simp only [not_or, Matrix.ext_iff_mulVec, not_forall, neg_mulVec] at c
  obtain ⟨⟨a, ha⟩, b, hb⟩ := c
  rcases h (a + b) with k | k <;> rw [mulVec_add, mulVec_add] at k
  · exact ha (by rwa [(h b).resolve_right hb, add_left_inj] at k)
  · exact hb (by rwa [(h a).resolve_left ha, neg_add, add_right_inj] at k)

theorem w479722 {R : Type} [CommRing R] {M : Matrix (Fin 2) (Fin 2) R} (h : IsUnit M.det) {a : Fin 2 → R}
    (a0 : a ≠ 0) : M *ᵥ a ≠ 0 := fun z =>
  a0 (by rw [← one_mulVec a, ← nonsing_inv_mul M h, ← mulVec_mulVec, z, mulVec_zero])

theorem w097059 (h₄ : σ P.c₄ = P'.c₄) (h₆ : σ P.c₆ = P'.c₆) : ∃ (c : ℂ) (M : PeriodPair), c ≠ 0 ∧
    (∀ z, z ∈ M.lattice ↔ c * z ∈ (w177084 P'.τ).lattice) ∧ M.g₂ = σ (w177084 P.τ).g₂ ∧
    M.g₃ = σ (w177084 P.τ).g₃ ∧ ∀ x w, M.weierstrassP w = σ x ↔
      σ (x / P.u) = (w177084 P'.τ).weierstrassP (c * w) / P'.u := by
  have a := (map_ne_zero σ).2 (w004220 P)
  have b := w004220 P'
  obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq (σ P.u / P'.u) two_pos
  have c0 : c ≠ 0 := fun z => div_ne_zero a b (by rw [← e, z]; simp)
  obtain ⟨M, m, g₂, g₃, w⟩ := w577245 (w177084 P'.τ) c0
  simp only [w196953.c₄, w196953.c₆, w235363, w325411, map_div₀, map_mul, map_pow, map_ofNat] at h₄ h₆
  refine ⟨c, M, c0, m, ?_, ?_, fun x z => ?_⟩
  · rw [g₂, pow_mul c 2 2, e]; field_simp at h₄ ⊢; linear_combination -h₄
  · rw [g₃, pow_mul c 2 3, e]; field_simp at h₆ ⊢; linear_combination -h₆
  · rw [(w z).1, e, map_div₀, div_eq_iff a, eq_comm]; ring_nf

theorem v939934 (h : w891620 X P.τ Q.τ) (p₄ : σ P.c₄ = P'.c₄) (p₆ : σ P.c₆ = P'.c₆) (w979212 : σ Q.c₄ = Q'.c₄)
    (w062541 : σ Q.c₆ = Q'.c₆) : ∃ X', w891620 X' P'.τ Q'.τ ∧ ∀ N M M', 1 < N → v667774 σ P P' N M → v667774 σ Q Q' N M' →
      v040221 N X' * M = M' * v040221 N X ∨ v040221 N X' * M = -(M' * v040221 N X) := by
  obtain ⟨c, M₁, c0, m₁, a₂, a₃, w₁⟩ := w097059 p₄ p₆
  obtain ⟨d, M₂, d0, m₂, b₂, b₃, w₂⟩ := w097059 w979212 w062541
  obtain ⟨β, w564077, hβ⟩ := w269820 h
  obtain ⟨k₁, k₂⟩ := w502884 (σ : ℂ →+* ℂ) a₂ a₃ b₂ b₃ w564077 hβ.v509008
  simp only [RingHom.coe_coe] at k₁ k₂
  have e : ∀ z, d * (σ β * (z / c)) = d * σ β / c * z := fun z => by ring
  have e' : ∀ z, c * (z / c) = z := fun z => by field_simp
  obtain ⟨X', h', hβ'⟩ := w156962 (τ := P'.τ) (τ' := Q'.τ) (β := d * σ β / c) (by simp [c0, d0, w564077])
    fun ω k => by rw [← e, ← m₂]; exact k₁ _ (by rwa [m₁, e'])
  refine ⟨X', h', fun N M M' w966260 r r' => v484508 fun a => ?_⟩
  have : Fact (1 < N) := ⟨w966260⟩
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  have k := k₂ (w030968 N a P.τ) (w318431.not.2 a0) (w030968 N (M *ᵥ a) P'.τ / c)
    (by rw [m₁, e']; exact w318431.not.2 (w479722 r.2.2.1 a0)) (by rw [w₁, e']; exact r.2.2.2 a a0)
  rw [m₂, w₂, e, (hβ.w504903 a).1, (hβ.w504903 a).2, (hβ'.w504903 _).1, (hβ'.w504903 _).2] at k
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  by_cases z : v040221 N X *ᵥ a = 0
  · rw [k.1.1 z, z]; simp
  by_contra n
  rw [not_or] at n
  exact v752461.w475658 N _ _ (k.1.not.1 z) (w479722 r'.2.2.1 z) n.1 n.2 Q'.τ
    ((div_left_inj' (w004220 Q')).1 ((k.2 z).symm.trans (r'.2.2.2 _ z)))

theorem w208038 (N : ℕ) (g : SL(2, ℤ)) : (v040221 N g.1).det = 1 :=
  ((Int.castRingHom (ZMod N)).map_det g.1).symm.trans (by rw [g.2, map_one])

theorem w574632 (N : ℕ) (X Y : w935529) : v040221 N (X * Y) = v040221 N X * v040221 N Y := Matrix.map_mul (f := Int.castRingHom _)

theorem w510203 (P : w196953) (N : ℕ) (a : Fin 2 → ZMod N) : w709496 0 N a P.τ = P.c₄ * P.c₆ * P.x N a := by
  have := w004220 P
  simp only [w709496, w196953.c₄, w196953.c₆, w196953.x, ← P.w739387]
  field_simp

theorem v418731 (N : ℕ) [NeZero N] : IsPrimitiveRoot (w996617 N) N := by
  have h := ZMod.stdAddChar_coe (N := N) 1
  simp only [Int.cast_one, mul_one] at h
  rw [w996617, h]
  exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)

theorem rel (n₄ : P.c₄ ≠ 0) (w294147 : P.c₆ ≠ 0) (h₄ : σ P.c₄ = P'.c₄) (h₆ : σ P.c₆ = P'.c₆) (N : ℕ) [NeZero N]
    (w966260 : 1 < N) : ∃ M, v667774 σ P P' N M ∧ σ (w996617 N) = w996617 N ^ M.det.val := by
  have : Fact (1 < N) := ⟨w966260⟩
  obtain ⟨i, iN, co, w070244⟩ := ((v418731 N).isPrimitiveRoot_iff).1 ((v418731 N).map_of_injective σ.injective)
  obtain ⟨s, w410163⟩ := (ZMod.isUnit_iff_coprime i N).2 co
  have hs : σ (w996617 N) = w996617 N ^ (s : ZMod N).val := by rw [w410163, ZMod.val_cast_of_lt iN, w070244]
  let ι := {a : Fin 2 → ZMod N // a ≠ 0}
  let : MulAction SL(2, ℤ) ι :=
    { smul g a := ⟨v040221 N g.1 *ᵥ a.1, w479722 (by simp [w208038]) a.2⟩
      one_smul a := Subtype.ext (show v040221 N (1 : SL(2, ℤ)).1 *ᵥ a.1 = a.1 by simp)
      mul_smul g h a := Subtype.ext (show v040221 N (g.1 * h.1) *ᵥ a.1 = v040221 N g.1 *ᵥ v040221 N h.1 *ᵥ a.1 by
        rw [w574632, mulVec_mulVec]) }
  let D : (ZMod N)ˣ → ι → ι := fun t a => ⟨!![t.1, 0; 0, 1] *ᵥ a.1, w479722 (by simp) a.2⟩
  have w026565 : ∀ t a, D t⁻¹ (D t a) = a := fun t a => Subtype.ext (by
    simp only [D, mulVec_mulVec, mul_fin_two]; simp [← one_fin_two])
  let l : ι ≃ ι := ⟨D s, D s⁻¹, w026565 s, fun a => w026565 s⁻¹ a⟩
  choose β m ex using fun a : ι => v752461.w880639 0 N a.1 a.2
  let f : (⊤ : Subfield ℂ) →+* ℂ := (σ : ℂ →+* ℂ).comp (Subfield.subtype _)
  obtain ⟨σ', e'⟩ := v752461.w271300 (p := N) ⊤ (fun _ _ => trivial) f
  obtain ⟨g, hg⟩ := v752461.w234589 (w603236 w017905)
    w091718.2.2.2.2.1
    (fun (a : ι) τ => w258430 0 N * w709496 0 N a.1 τ) (fun a k => ⟨β a k, m a k⟩) N ex
    (fun g a τ => congrArg _ (v752461.w445416 0 N g a.1 τ)) σ' l
    (fun a k => Subtype.ext ((e' _ _).symm.trans (v752461.w012736 0 N a.1 s σ _ _ a.2 s.isUnit hs (ex a)
      (by convert ex (l a); ext j; fin_cases j <;> simp [l, D, dotProduct]) k)))
    ⊤ (fun _ _ => trivial) f e' P.τ P'.τ (fun _ => trivial) trivial
    (show w949631 P'.τ = σ (w949631 P.τ) by rw [v638593, v638593, map_pow, h₄])
  have d : (!![s.1, 0; 0, 1] * v040221 N (g⁻¹).1).det = s := by rw [det_mul, w208038]; simp
  refine ⟨!![s.1, 0; 0, 1] * v040221 N (g⁻¹).1, ⟨h₄, h₆, by rw [d]; exact s.isUnit, fun a a0 => ?_⟩, by rwa [d]⟩
  have k := hg (g⁻¹ • (⟨a, a0⟩ : ι))
  simp only [smul_inv_smul] at k
  change σ (_ * w709496 0 N a P.τ) = _ * w709496 0 N (_ *ᵥ v040221 N (g⁻¹).1 *ᵥ a) P'.τ at k
  rw [w510203, w510203, mulVec_mulVec, ← h₄, ← h₆] at k
  simpa [w258430, n₄, w294147, NeZero.ne N, map_ofNat] using k

theorem w236938 {a b : ℤ} (h : ∀ N : ℕ, 1 < N → (a : ZMod N) = b) : a = b := by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h ((b - a).natAbs + 2) (by omega))
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by omega)
  omega

theorem conj : v089376 := fun σ P => ⟨by
  obtain ⟨τ, h⟩ := w091718.1.1 (σ (w949631 P.τ))
  obtain ⟨P', -, k⟩ := w935094 h.symm
  exact ⟨P', k⟩, fun P' c h₄ h₆ => ⟨fun X h => by
  have i₄ : σ.symm P'.c₄ = P.c₄ := by simp [← h₄]
  have i₆ : σ.symm P'.c₆ = P.c₆ := by simp [← h₆]
  obtain ⟨X', h', k⟩ := v939934 h i₄ i₆ i₄ i₆
  obtain ⟨n, rfl⟩ := c X' h'
  have s : ∀ N : ℕ, 1 < N → ∃ t : ZMod N, v040221 N X = t • 1 := fun N w966260 => by
    have : NeZero N := ⟨by omega⟩
    obtain ⟨M, r, -⟩ := rel (by simp [← h₄, (w427085 c).1]) (by simp [← h₆, (w427085 c).2]) i₄ i₆ N w966260
    have u := (isUnit_iff_isUnit_det M).2 r.2.2.1
    have e : v040221 N (n • 1) = (n : ZMod N) • 1 := by
      ext i j; simp only [map_apply, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp
    rcases k N M M w966260 r r with k | k <;> rw [e] at k
    · exact ⟨n, u.mul_left_cancel (by simpa using k.symm)⟩
    · exact ⟨-n, u.mul_left_cancel (by simpa using (neg_eq_iff_eq_neg.2 k).symm)⟩
  refine ⟨X 0 0, Matrix.ext fun i j => w236938 fun N w966260 => ?_⟩
  obtain ⟨t, e⟩ := s N w966260
  have e := fun i j => congrFun (congrFun e i) j
  simp only [map_apply] at e
  fin_cases i <;> fin_cases j <;> simp [e], rel (w427085 c).1 (w427085 c).2 h₄ h₆⟩⟩

theorem w528651 {Y : w935529} {τ₁ τ₂ τ₃ : ℍ} (hX : w891620 X τ₂ τ₃) (hY : w891620 Y τ₁ τ₂) : w891620 (X * Y) τ₁ τ₃ := by
  refine ⟨by rw [det_mul]; exact mul_pos hX.1 hY.1, ?_⟩
  simp only [mul_apply, Fin.sum_univ_two]
  push_cast
  linear_combination ((X 0 0 : ℂ) - X 1 0 * τ₃) * hY.2 + ((Y 1 0 : ℂ) * τ₁ + Y 1 1) * hX.2

theorem w279471 {τ' : ℍ} (c : w192991 τ) (h : w891620 X τ τ') : w192991 τ' := fun Y y => by
  have a : w891620 X.adjugate τ' τ :=
    ⟨by simpa [det_adjugate] using h.1, by simp [adjugate_fin_two]; linear_combination -h.2⟩
  obtain ⟨k, e⟩ := c _ (w528651 a (w528651 y h))
  have e2 : X.det • X.det • Y = X.det • k • (1 : w935529) := by
    have := congrArg (X * · * X.adjugate) e
    simpa only [← Matrix.mul_assoc, mul_adjugate, Matrix.mul_assoc _ X, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_comm k] using this
  rw [smul_right_inj h.1.ne'] at e2
  have w694113 := fun i j => congrFun (congrFun e2 i) j
  refine ⟨Y 0 0, (smul_right_inj h.1.ne').1 ?_⟩
  rw [e2, smul_smul]
  simpa using congrArg (· • (1 : w935529)) (w694113 0 0).symm

theorem w562489 : w378099 := fun σ P Q P' Q' X c h w372653 w482091 => by
  obtain ⟨P₁, w801325, p₄, p₆⟩ := w935094 w372653
  obtain ⟨Q₁, w182585, w979212, w062541⟩ := w935094 w482091
  obtain ⟨X', h', k⟩ := v939934 h p₄ p₆ w979212 w062541
  have w716020 := w427085 c
  have w824767 := w427085 (w279471 c h)
  have s : ∀ N : ℕ, 1 < N → ∃ M M' : w892617 N, IsUnit M'.det ∧ M.det = M'.det ∧
      (v040221 N X' * M = M' * v040221 N X ∨ v040221 N X' * M = -(M' * v040221 N X)) := fun N w966260 => by
    have : NeZero N := ⟨by omega⟩
    obtain ⟨M, r, d⟩ := rel w716020.1 w716020.2 p₄ p₆ N w966260
    obtain ⟨M', r', d'⟩ := rel w824767.1 w824767.2 w979212 w062541 N w966260
    exact ⟨M, M', r'.2.2.1, ZMod.val_injective N ((v418731 N).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      (d.symm.trans d')), k N M M' w966260 r r'⟩
  refine ⟨X', w801325 ▸ w182585 ▸ h', w236938 fun N w966260 => ?_, fun pr n Y e => ?_, fun N M M' w966260 r r' => ?_⟩
  · obtain ⟨M, M', u, d, e⟩ := s N w966260
    have w293067 : ∀ Z : w935529, (v040221 N Z).det = Z.det := fun Z => ((Int.castRingHom (ZMod N)).map_det Z).symm
    refine u.mul_left_cancel ?_
    rcases e with e | e <;> simpa [det_neg, w293067, d, mul_comm] using congrArg det e
  · by_contra nu
    have n0 : n ≠ 0 := by rintro rfl; simpa [e] using h'.1
    obtain ⟨M, M', u, -, r⟩ := s n.natAbs (by rw [Int.isUnit_iff] at nu; omega)
    have z : v040221 n.natAbs X' = 0 := by
      ext i j; simp [e, -zsmul_eq_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd n n.natAbs).2 (by simp)]
    have z' : v040221 n.natAbs X = 0 := ((isUnit_iff_isUnit_det M').2 u).mul_left_cancel (by
      rcases r with r | r <;> simpa [z] using r.symm)
    choose Z w512847 using fun i j => Int.natAbs_dvd.1
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (X i j) n.natAbs).1 (congrFun (congrFun z' i) j))
    exact nu (pr n (of Z) (Matrix.ext w512847))
  · obtain rfl := w019407 (by simp [← p₄, w716020.1]) (by simp [← p₆, w716020.2]) w801325 (p₄.symm.trans r.1) (p₆.symm.trans r.2.1)
    obtain rfl := w019407 (by simp [← w979212, w824767.1]) (by simp [← w062541, w824767.2]) w182585 (w979212.symm.trans r'.1) (w062541.symm.trans r'.2.1)
    exact k N M M' w966260 r r'

end w461327.C

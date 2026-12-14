import P.M62493
import P.M96404
import P.M57578
import P.M93877

set_option autoImplicit false
noncomputable section
namespace w581521.w248003.A
open Matrix w581521.L w581521.E.w590302 Module
open w209888 (w579530)
open w692049 (w277309)
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K] {π π' g g' : w427199 n K}

variable (L π π') in
structure v667774 : Prop where
  id : π * π = π
  w537118 : πᵀ * w825663 L K = w825663 L K * π
  sub : ∀ x, ad L K (π *ᵥ x) * π = π * ad L K (π *ᵥ x)
  w481399 : ∀ x, ad L K (π *ᵥ x) * π' = 0
  w433060 : ∀ c, ad L K c * π = 0 → π' *ᵥ c = c
  o : π * π' = 0
variable (π π') in
def w768082 : NonUnitalSubalgebra K (w427199 n K) where
  carrier := {X | X * π = π * X ∧ X * π' = 0}
  add_mem' a b := ⟨by rw [add_mul, mul_add, a.1, b.1], by rw [add_mul, a.2, b.2, add_zero]⟩
  zero_mem' := ⟨by simp, by simp⟩
  mul_mem' a b := ⟨by rw [mul_assoc, b.1, ← mul_assoc, a.1, mul_assoc], by rw [mul_assoc, b.2, mul_zero]⟩
  smul_mem' c _ a := ⟨by rw [smul_mul_assoc, mul_smul_comm, a.1], by rw [smul_mul_assoc, a.2, smul_zero]⟩
variable (L π π') in
def w228282 (g : w427199 n K) : Prop := w954675 L g ∧ g * π = π * g ∧ g * π' = π'
section
omit [CharZero K]
theorem w145796 (u : (w825663 L K).det ≠ 0) {y : w295602 n K} (h : ∀ x, x ⬝ᵥ w825663 L K *ᵥ y = 0) : y = 0 :=
  eq_zero_of_mulVec_eq_zero u (funext fun i => by simpa using h (Pi.single i 1))
theorem w793695 : w228282 L π π' g ↔ w954675 L g ∧ g - 1 ∈ w768082 π π' := and_congr_right fun _ => by
  show _ ↔ _ ∧ _
  rw [sub_mul, mul_sub, sub_mul, one_mul, mul_one, one_mul, sub_left_inj, sub_eq_zero]
theorem w228282.mul (a : w228282 L π π' g) (b : w228282 L π π' g') : w228282 L π π' (g * g') :=
  ⟨a.1.mul b.1, by rw [mul_assoc, b.2.1, ← mul_assoc, a.2.1, mul_assoc], by rw [mul_assoc, b.2.2, a.2.2]⟩
theorem w228282.v122109 : w228282 L π π' 1 := ⟨fun x => by simp, by simp, one_mul _⟩
theorem w228282.pow (a : w228282 L π π' g) (k : ℕ) : w228282 L π π' (g ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact w228282.v122109
  | succ k ih => rw [pow_succ]; exact ih.mul a
theorem w228282.v308409 (a : w228282 L π π' g) (i : g * g' = 1) : w228282 L π π' g' := by
  have i' := mul_eq_one_comm.1 i
  refine ⟨a.1.v308409 i, ?_, ?_⟩
  · rw [← mul_one (g' * π), ← i, ← mul_assoc, mul_assoc g', ← a.2.1, ← mul_assoc, i', one_mul]
  · conv_lhs => rw [← a.2.2, ← mul_assoc, i', one_mul]
theorem w228282.v062926 (a : w228282 L π π' g) {c : w295602 n K} (h : π' *ᵥ c = c) : g *ᵥ c = c := by rw [← h, mulVec_mulVec, a.2.2]
variable (r : v667774 L π π')
include r
theorem v667774.pp (x : w295602 n K) : π *ᵥ π *ᵥ x = π *ᵥ x := by rw [mulVec_mulVec, r.id]
theorem v667774.v430934 {x : w295602 n K} (h : π *ᵥ x = x) : ad L K x ∈ w768082 π π' := h ▸ ⟨r.sub x, r.w481399 x⟩
theorem v667774.w059037 {x y : w295602 n K} (h : ad L K y * π = π * ad L K y) (m : π *ᵥ x = x) : π *ᵥ ad L K y *ᵥ x = ad L K y *ᵥ x := by
  rw [mulVec_mulVec, ← h, ← mulVec_mulVec, m]
theorem v667774.v089970 {y : w295602 n K} (h : ad L K y * π = π * ad L K y) : ad L K (y - π *ᵥ y) * π = 0 := ext_iff_mulVec.2 fun x => by
  rw [← mulVec_mulVec, w550753, sub_mulVec, w605519 (π *ᵥ y), mulVec_mulVec y, r.sub, ← mulVec_mulVec, w605519 (π *ᵥ x), mulVec_neg,
    neg_neg, r.w059037 h (r.pp x), sub_self, zero_mulVec]
theorem v667774.act' {x y : w295602 n K} (h : ad L K y * π = π * ad L K y) (m : π *ᵥ x = x) : ad L K (π *ᵥ y) *ᵥ x = ad L K y *ᵥ x := by
  have := congrArg (· *ᵥ x) (r.v089970 h)
  simp only [← mulVec_mulVec, m, w550753, sub_mulVec, zero_mulVec] at this
  exact (sub_eq_zero.1 this).symm
theorem v667774.v027078 (x y : w295602 n K) : (π *ᵥ x) ⬝ᵥ w825663 L K *ᵥ y = x ⬝ᵥ w825663 L K *ᵥ π *ᵥ y := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, r.w537118]
theorem v667774.v509008 {x : w295602 n K} : x ∈ LinearMap.range π.mulVecLin ↔ π *ᵥ x = x := ⟨fun ⟨y, e⟩ => e ▸ r.pp y, fun h => ⟨x, h⟩⟩
theorem v667774.v056009 : Lie.Sub L (LinearMap.range π.mulVecLin) := fun _ a _ b => r.v509008.2 (r.w059037 (r.v430934 (r.v509008.1 a)).1 (r.v509008.1 b))
theorem v667774.w831843 (u : (w825663 L K).det ≠ 0) {y : w295602 n K} (h : ∀ x, π *ᵥ ad L K y *ᵥ π *ᵥ x = ad L K y *ᵥ π *ᵥ x) :
    ad L K y * π = π * ad L K y := ext_iff_mulVec.2 fun x => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← h, ← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
  exact w145796 u fun w => by
    rw [← r.v027078, ← neg_eq_zero, ← w519622, ← h, r.v027078, mulVec_sub π, r.pp, sub_self, mulVec_zero, dotProduct_zero]
theorem v667774.w597550 (u : (w825663 L K).det ≠ 0) (x : w295602 n K) : ad L K (π' *ᵥ x) * π = 0 ∧ π * ad L K (π' *ᵥ x) = 0 := by
  have k : ∀ y, ad L K (π' *ᵥ x) *ᵥ π *ᵥ y = 0 := fun y => by rw [w605519, mulVec_mulVec, r.w481399, zero_mulVec, neg_zero]
  exact ⟨ext_iff_mulVec.2 fun y => by rw [← mulVec_mulVec, k, zero_mulVec], ext_iff_mulVec.2 fun y => by
    rw [← mulVec_mulVec, zero_mulVec]
    exact w145796 u fun z => by rw [← r.v027078, ← neg_eq_zero, ← w519622, k, zero_dotProduct]⟩
end

theorem w246652 (φ : K →ₗ[ℚ] ℚ) (A : w427199 n ℚ) (y : w295602 n K) : φ ∘ (v083616 K A *ᵥ y) = A *ᵥ (φ ∘ y) := funext fun i => by
  simp [mulVec, dotProduct, ← Rat.smul_def]
theorem w022520 (x : w295602 n ℚ) : v083616 K (ad L ℚ x) = ad L K fun i => (x i : K) := w600122 _ x
theorem w242750 (A : w427199 n ℚ) (x : w295602 n ℚ) : (v083616 K A *ᵥ fun i => (x i : K)) = fun i => ((A *ᵥ x) i : K) := w101144 _ A x
theorem v667774.map {π π' : w427199 n ℚ} (r : v667774 L π π') (K : Type) [Field K] [CharZero K] : v667774 L (v083616 K π) (v083616 K π') := by
  have k : ∀ x, ad L K (v083616 K π *ᵥ x) ∈ w768082 (v083616 K π) (v083616 K π') := fun x =>
    (Submodule.span_le (p := (w768082 (v083616 K π) (v083616 K π')).toSubmodule.comap (w447472 L K ∘ₗ (v083616 K π).mulVecLin))).2 (by
      rintro _ ⟨x, -, rfl⟩
      show ad L K (v083616 K π *ᵥ _) ∈ w768082 _ _
      rw [w242750, ← w022520]
      exact ⟨by rw [← map_mul, r.sub, map_mul], by rw [← map_mul, r.w481399, map_zero]⟩) ((w395428 (U := ⊤)).2 fun _ => trivial)
  refine ⟨by rw [← map_mul, r.id], by rw [← w367697 (Rat.castHom K), ← w680019, ← map_mul, r.w537118, map_mul], fun x => (k x).1,
    fun x => (k x).2, fun c h => funext fun i => sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_),
    by rw [← map_mul, r.o, map_zero]⟩
  rw [map_sub, sub_eq_zero]
  refine congrFun ((w246652 φ π' c).trans (r.w433060 _ (ext_iff_mulVec.2 fun x => ?_))) i
  rw [← mulVec_mulVec, w605519, ← w246652, w022520, ← w242750, w605519, mulVec_mulVec, h, zero_mulVec, zero_mulVec, neg_zero, neg_eq_zero]
  exact funext fun _ => φ.map_zero
theorem w228282.map {π π' g : w427199 n ℚ} (a : w228282 L π π' g) (K : Type) [Field K] [CharZero K] : w228282 L (v083616 K π) (v083616 K π') (v083616 K g) :=
  ⟨w473014 _ a.1, by rw [← map_mul, a.2.1, map_mul], by rw [← map_mul, a.2.2]⟩

theorem w343748 (w924829 : F.w311857) (w485162 : F.w814132) {D : w063846} {U y} (t : D.v970510 U y) : ∃ π π', v667774 D.L π π' ∧ (∀ x, x ∈ U ↔ π *ᵥ x = x) ∧
    ∀ x, x ∈ D.w481399 U ↔ π' *ᵥ x = x := by
  have u := w084195 (R := ℚ) D.mem
  obtain ⟨N, w314287, hN⟩ := (w924829 D U _ t.1).1
  choose b w747348 w583709 using fun j => hN (Pi.single j 1)
  have N' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w314287.ne'
  obtain ⟨π, m, k⟩ : ∃ π : w427199 D.n ℚ, (∀ x, π *ᵥ x ∈ U) ∧ ∀ x ∈ U, w825663 D.L ℚ *ᵥ x = πᵀ *ᵥ w825663 D.L ℚ *ᵥ x :=
    ⟨of fun i j => (N : ℚ)⁻¹ * w684624 (b j) i, fun x => by
      rw [mulVec_eq_sum]; exact sum_mem fun j _ => U.smul_of_tower_mem _ (U.smul_mem (N : ℚ)⁻¹ (w747348 j)), fun x a => funext fun j => by
      have := w583709 j x a
      rw [sub_dotProduct, sub_eq_zero, smul_dotProduct, show w684624 (Pi.single j 1) = Pi.single j 1 from funext fun i => by
        simp [w684624, Pi.single_apply], single_one_dotProduct] at this
      show _ = ((N : ℚ)⁻¹ • w684624 (b j)) ⬝ᵥ _
      rw [smul_dotProduct, ← this, inv_smul_smul₀ N']⟩
  have e : w825663 D.L ℚ * π = πᵀ * w825663 D.L ℚ * π := ext_iff_mulVec.2 fun x => by simpa only [← mulVec_mulVec] using k _ (m x)
  have w537118 : πᵀ * w825663 D.L ℚ = w825663 D.L ℚ * π := by
    have := congrArg transpose e
    rwa [transpose_mul, transpose_mul, transpose_mul, transpose_transpose, w804354, ← mul_assoc, ← e] at this
  have kf : ∀ x y, (π *ᵥ x) ⬝ᵥ w825663 D.L ℚ *ᵥ y = x ⬝ᵥ w825663 D.L ℚ *ᵥ π *ᵥ y := fun x y => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, w537118]
  have f : ∀ x ∈ U, π *ᵥ x = x := fun x a => sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero u (by
    rw [mulVec_sub, k x a, mulVec_mulVec, mulVec_mulVec, w537118, sub_self]))
  obtain ⟨p, hp⟩ := (D.w481399 U).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  obtain ⟨π', m', f'⟩ : ∃ π' : w427199 D.n ℚ, (∀ x, π' *ᵥ x ∈ D.w481399 U) ∧ ∀ x ∈ D.w481399 U, π' *ᵥ x = x :=
    ⟨LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ p), fun z => by rw [LinearMap.toMatrix'_mulVec]; exact (p z).2, fun z hz => by
      rw [LinearMap.toMatrix'_mulVec]; exact congrArg Subtype.val (LinearMap.congr_fun hp ⟨z, hz⟩)⟩
  refine ⟨π, π', ⟨ext_iff_mulVec.2 fun x => by rw [← mulVec_mulVec, f _ (m x)], w537118, fun x => ext_iff_mulVec.2 fun z => ?_,
    fun x => ext_iff_mulVec.2 fun z => by rw [← mulVec_mulVec, w860166.1 (m' z) _ (m x), zero_mulVec], fun c h => f' c (w860166.2
      fun x a => by rw [w605519, ← f x a, mulVec_mulVec, h, zero_mulVec, neg_zero]), ext_iff_mulVec.2 fun z => ?_⟩,
    fun x => ⟨f x, fun h => h ▸ m x⟩, fun x => ⟨f' x, fun h => h ▸ m' x⟩⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, ← f _ (t.1.2.1 _ (m x) _ (m z)), ← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
    exact w145796 u fun w => by
      rw [← kf, ← neg_eq_zero, ← w519622, ← f _ (t.1.2.1 _ (m x) _ (m w)), kf, mulVec_sub π, f _ (m z), sub_self, mulVec_zero,
        dotProduct_zero]
  · rw [← mulVec_mulVec, zero_mulVec]
    refine w145796 u fun w => ?_
    rw [← kf]
    have a := ((w485162 D U y).2 t).2.1.ge (m w)
    generalize π *ᵥ w = v at a
    induction a using Submodule.span_induction with
    | mem v a => obtain ⟨x, a, x', -, rfl⟩ := a; rw [w519622, w860166.1 (m' z) x a, mulVec_zero, dotProduct_zero, neg_zero]
    | zero => exact zero_dotProduct _
    | add _ _ _ _ a b => rw [add_dotProduct, a, b, add_zero]
    | smul _ _ _ a => rw [smul_dotProduct, a, smul_zero]

omit [CharZero K] in
theorem w795066 (r : v667774 L π π') (u : (w825663 L K).det ≠ 0) (a : w954675 L g) (i : g * g' = 1) (h : ∀ x, π *ᵥ x = x → π *ᵥ g *ᵥ x = g *ᵥ x)
    (h' : ∀ x, π *ᵥ x = x → ∃ y, π *ᵥ y = y ∧ g *ᵥ y = x) (c : g * π' = π') : w228282 L π π' g :=
  ⟨a, ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← h _ (r.pp x), ← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
    refine w145796 u fun w => ?_
    obtain ⟨y, e, e'⟩ := h' _ (r.pp w)
    rw [← r.v027078, ← e', ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, a.w825663 i, ← e, r.v027078, mulVec_sub π, r.pp,
      sub_self, mulVec_zero, dotProduct_zero], c⟩

theorem w047945 (A : w427199 n ℚ) : ∃ (d : ℤ) (P : w427199 n ℤ), d ≠ 0 ∧ v930430 ℚ P = (d : ℚ) • A := by
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : Fin n × Fin n => A p.1 p.2
  choose T hT using hd
  exact ⟨d, of fun i j => T (i, j), nonZeroDivisors.ne_zero d0, Matrix.ext fun i j => by simpa using hT (i, j)⟩
theorem w899560 (f : w427199 n ℚ →ₗ[ℚ] ℚ) {A : w427199 n ℤ} (h : ∀ N : ℕ, 0 < N → ∃ B, w217210 N A B ∧ f (v930430 ℚ B) = 0) : f (v930430 ℚ A) = 0 := by
  obtain ⟨d, P, d0, e⟩ := w047945 (of fun i j => f (single i j 1))
  have k : ∀ B : w427199 n ℤ, d * f (v930430 ℚ B) = (∑ i, ∑ j, B i j * P i j : ℤ) := fun B => by
    rw [matrix_eq_sum_single (v930430 ℚ B)]
    simp only [map_sum, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show (P i j : ℚ) = d * f (single i j 1) from congrFun (congrFun e i) j, mul_left_comm, ← smul_eq_mul (B i j : ℚ), ← map_smul,
      smul_single, smul_eq_mul, mul_one]
    rfl
  refine (mul_eq_zero.1 ((k A).trans (Int.cast_eq_zero.2 ?_))).resolve_left (Int.cast_ne_zero.2 d0)
  obtain ⟨B, c, z⟩ := h _ (Nat.succ_pos (∑ i, ∑ j, A i j * P i j).natAbs)
  have e1 := k (A - B)
  rw [map_sub, map_sub, z, sub_zero, k, Int.cast_inj] at e1
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Dvd.dvd.trans (Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ =>
    (c i j).mul_right (P i j)) e1.symm.dvd) (Nat.lt_succ_self _)

def w519620 : Prop := ∀ (D : w063846) U y π π', D.v970510 U y → v667774 D.L π π' → (∀ x, x ∈ U ↔ π *ᵥ x = x) → (∀ x, x ∈ D.w481399 U ↔ π' *ᵥ x = x) →
  ∀ x ∈ U, ad D.L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ D.w499190 3, w228282 D.L π π' (w656176 ℚ γ) ∧ A = w656176 ℚ γ - 1}
open w234091 w234091.w380002 w581521.v286093 in
theorem w150299 (S : w911996) (base : w006228) (w095070 : w288750) (w548667 : v286093) (alg : w655437) (w485162 : F.w814132) (w599009 : F.w997614) (w590779 : F.w078834) (w331580 : F.w410663)
    (hx : v568754.w444342) (c1 : v739701) (c2 : F.w171972) (w905775 : w790561) : w519620 := by
  intro D U y π π' ht r mU w922812
  have u := w084195 (R := ℚ) D.mem
  obtain ⟨_, θ, 𝒯, b⟩ := base D 3 three_pos dvd_rfl
  replace alg := alg D 3 _ θ 𝒯 three_pos dvd_rfl b
  have w977970 := (alg U y ht.1).1
  obtain ⟨B, h, U', hB, hh, ⟨w, hw, w579066⟩, w511153, w403806, w109547, mono⟩ := w548667 D 3 _ θ 𝒯 three_pos dvd_rfl b _ w977970
  obtain ⟨⟨T, s1, s2⟩, w624511⟩ := (w095070 D 3 _ θ 𝒯 three_pos dvd_rfl b _).1 (w290344 hh)
  obtain ⟨f, f1, z, w617143, w020316⟩ : ∃ f ∈ T, ∃ z ∈ D.v460018 U y, f z ≠ 0 := by
    by_contra! k
    exact w579066 (w624511.subset (w253176 (fun z a => s2.symm.subset ⟨a.1, fun f l => k f l z a⟩) hw)).2
  obtain ⟨O, w802905, w538570⟩ := continuousOn_iff'.1 ((hx D).2.1 f (s1 f1).1).1 {0}ᶜ isOpen_compl_singleton
  obtain ⟨x, x1, hg⟩ := w590779 D U y O ht.1 w802905 ⟨z, (w538570.subset ⟨w020316, w617143.1⟩).1, w617143⟩
  obtain ⟨ε, a, x', hx', ex⟩ := w511153 x (w828154 _ _ hg.1) fun h0 => (w538570.symm.subset ⟨x1, hg.1.1⟩).1 ((s2.subset ⟨hg.1.1, h0⟩).2 f f1)
  have w554734 := hB.trans (w368519 w977970.1)
  have m₂ := ((S.C D).one x' (w554734 hx') x fun _ => ε.1).2 ⟨ε, a, ex, fun _ _ => w608540⟩
  obtain ⟨δ, a', ⟨t, t1, t2⟩, w995028⟩ := w905775 D (w964141 (S.C D)) _ x' x _ U y B (c1 D _) m₂ ht.1 hx' w554734 w403806 fun b k =>
    ⟨b, hB k, w439826 (T := w964141 (S.C D)) (N := 3) (v := fun _ => 1) m₂ ⟨fun _ => 1, ((S.C D).one b (w554734 k) b _).2
      ⟨1, one_mem _, (v286093.v834731 b).symm, fun _ _ => w608540⟩, w608540⟩⟩
  rw [w758089 (hg.2 δ⁻¹ (inv_mem a') (by rwa [← t2, w107979]))] at w995028
  have key : ∀ v ∈ U'.map (w430843 ε).mulVecLin, ad D.L ℚ v ∈
      Submodule.span ℚ {A | ∃ γ ∈ D.w499190 3, w228282 D.L π π' (w656176 ℚ γ) ∧ A = w656176 ℚ γ - 1} := by
    rintro _ ⟨v, mv, rfl⟩
    obtain ⟨_, c, γ, hγ, e⟩ := mono v mv
    refine (w490301 (v905798 a) v).symm ▸ ?_
    rw [e, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_mem fun i _ => ?_
    have m := mul_mem (mul_mem a (hγ i).1) (inv_mem a)
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, (w619373 ε).1, ← w283727, ← w283727]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, m, w793695.2 ⟨w787498 (v905798 m), ?_⟩, rfl⟩)
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (w768082 π π').toSubmodule _).1 fun φ hφ => ?_
    have := w899560 φ (A := (ε * γ i * ε⁻¹).1 - 1) fun N p => by
      obtain ⟨_, w383109, v, m₁, c⟩ := w995028 N p _ ((hγ i).2 x' hx')
      obtain ⟨β, w841755, rfl, c'⟩ := ((S.C D).one _ (w554734 ((hγ i).2 x' hx')) _ v).1 m₁
      have m' := mul_mem (mul_mem w841755 (hγ i).1) (inv_mem a)
      obtain ⟨g1, g2⟩ := c2 D U y _ m' ht (hg.2 _ m' (by rwa [ex, v286093.w963817, w107979, v286093.w963817]))
      refine ⟨(β * γ i * ε⁻¹).1 - 1, fun p' q => ?_, (Submodule.mem_dualAnnihilator φ).1 hφ _ ?_⟩
      · rw [sub_sub_sub_cancel_right]
        exact w587449 (w587449 (w917721 (w125699 c) (c' N p)) w608540) w608540 p' q
      · rw [map_sub, map_one]
        exact (w793695.1 (w795066 r u (w787498 (v905798 m')) (w619373 _).1 (fun x m => (mU _).1 (g1.le ⟨x, (mU x).2 m, rfl⟩))
          (fun x m => (g1.ge ((mU x).2 m)).imp fun _ k => ⟨(mU _).1 k.1, k.2⟩) (ext_iff_mulVec.2 fun x => by
            rw [← mulVec_mulVec]; exact g2 _ ((w922812 _).2 (r.w433060 _ (r.w597550 u x).1))))).2
    rwa [map_sub, map_one] at this
  have iso := fun γ (m : γ ∈ D.w499190 3) => w599009 D D _ U' x' ((w229411 D 3).2 γ (v905798 m)) (w109547 x' hx').1.1
  have li : ∀ v ∈ U'.map (w430843 ε).mulVecLin, ad D.L ℚ v ∈ w768082 π π' := fun v m =>
    (Submodule.span_le (p := (w768082 π π').toSubmodule)).2 (by rintro _ ⟨γ, -, k, rfl⟩; exact (w793695.1 k).2) (key v m)
  have le : U'.map (w430843 ε).mulVecLin ≤ U := ((w485162 D _ _).2 ((iso ε a).2.2.2.2 (w109547 x' hx').1)).2.1.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨v, m, v', m', rfl⟩
    have e := congrArg (· *ᵥ (v' - π *ᵥ v')) (li v m).2
    simp only [← mulVec_mulVec, r.w433060 _ (r.v089970 (li v' m').1), zero_mulVec] at e
    rw [mulVec_sub, sub_eq_zero] at e
    exact (mU _).2 (by rw [e]; exact r.w059037 (li v m).1 (r.pp v'))))
  obtain ⟨γ, m, s⟩ := (w331580 D U' x' (w109547 x' hx').1.1).2 3 U y ht.1 ((w828154 _ _).trans ((w977970.2.2 _ _ (alg U' x' (w109547 x' hx').1.1).1.1
    (w290344 hh) fun t a => (em (h t = 0)).elim (fun z => .inr ⟨w368519 w977970.1 a, z⟩)
      fun z => .inl (w253176 (w109547 x' hx').2 (w511153 t a z))).resolve_right fun s => w579066 (s hw).2))
  have q : w343542 (w430843 γ) = w656176 ℝ γ := E.w541783.w877267 γ
  have := Submodule.finrank_mono (((w485162 D U y).2 ht).2.2 _ _ (iso γ m).1 (by rw [← (iso γ m).2.1, q]; exact s))
  rw [w543474, ← w543474 ε U'] at this
  exact Submodule.eq_of_le_of_finrank_le le this ▸ key

inductive w125441 (H : w427199 n K) : w295602 n K → Prop
  | z : w125441 H 0
  | s (k : ℤ) (v : w295602 n K) : w125441 H (H *ᵥ v - (k : K) • v) → w125441 H v
theorem w652805 {E F H : w427199 n K} (h1 : E * F - F * E = H) (h2 : H * E - E * H = (2 : K) • E) (nil : IsNilpotent E) (v : w295602 n K) :
    w125441 H v := by
  obtain ⟨m, e⟩ := nil
  have w766643 : E * H = H * E - (2 : K) • E := by rw [← h2, sub_sub_cancel]
  have sh : ∀ (c : K) v, E *ᵥ (H *ᵥ v - c • v) = H *ᵥ E *ᵥ v - (c + 2) • E *ᵥ v := fun c v => by
    rw [mulVec_sub, mulVec_mulVec, w766643, sub_mulVec, smul_mulVec, mulVec_smul, add_smul, ← mulVec_mulVec]; abel
  have w357546 : ∀ (i : ℕ) u, E ^ (i + 1) *ᵥ F *ᵥ u = F *ᵥ E *ᵥ E ^ i *ᵥ u + ((i : K) + 1) • (H *ᵥ E ^ i *ᵥ u - (i : K) • E ^ i *ᵥ u) :=
    fun i u => by
    have b : ∀ w, E *ᵥ F *ᵥ w = F *ᵥ E *ᵥ w + H *ᵥ w := fun w => by
      rw [← h1, sub_mulVec, mulVec_mulVec, mulVec_mulVec, add_sub_cancel]
    induction i with
    | zero => simpa only [zero_add, pow_one, pow_zero, one_mulVec, Nat.cast_zero, one_smul, zero_smul, sub_zero] using b u
    | succ i ih =>
      rw [pow_succ' E (i + 1), ← mulVec_mulVec, ih, mulVec_add, b, mulVec_smul, sh, pow_succ' E i, ← mulVec_mulVec, Nat.cast_succ]
      module
  have w450000 : ∀ j i, i + j = m → ∀ u, E *ᵥ E ^ i *ᵥ u = 0 → w125441 H (E ^ i *ᵥ u) := fun j => by
    induction j with
    | zero => rintro i rfl u -; rw [show E ^ i = 0 from e, zero_mulVec]; exact .z
    | succ j ih =>
      intro i hi u z
      have e1 : E ^ (i + 1) *ᵥ (((i : K) + 1)⁻¹ • F *ᵥ u) = H *ᵥ E ^ i *ᵥ u - (i : K) • E ^ i *ᵥ u := by
        rw [mulVec_smul, w357546, z, mulVec_zero, zero_add, inv_smul_smul₀ (Nat.cast_add_one_ne_zero i)]
      refine .s i _ ?_
      rw [Int.cast_natCast, ← e1]
      exact ih _ (by omega) _ (by rw [e1, sh, z, mulVec_zero, smul_zero, sub_zero])
  have w456038 : ∀ w, w125441 H w → ∀ v, E *ᵥ v = w → w125441 H v := fun w a => by
    induction a with
    | z => exact fun v z => by simpa using w450000 m 0 (zero_add m) v (by simpa using z)
    | s k w _ ih => rintro v rfl; exact .s (k - 2) v (ih _ (by rw [sh]; push_cast; rw [sub_add_cancel]))
  have w475049 : ∀ (j : ℕ) v, E ^ j *ᵥ v = 0 → w125441 H v := fun j => by
    induction j with
    | zero => exact fun v z => by rw [pow_zero, one_mulVec] at z; exact z ▸ .z
    | succ j ih => exact fun v z => w456038 _ (ih _ (by rwa [mulVec_mulVec, ← pow_succ])) v rfl
  exact w475049 m v (by rw [e, zero_mulVec])
omit [CharZero K] in
theorem w064354 {H : w427199 n K} {v : w295602 n K} (h : w125441 H v) : v ∈ ⨆ k : ℤ, End.maxGenEigenspace (toLin' H) k := by
  induction h with
  | z => exact zero_mem _
  | s k v _ ih =>
    obtain ⟨S, hS⟩ : ∃ S, S = ⨆ k : ℤ, End.maxGenEigenspace (toLin' H) k := ⟨_, rfl⟩
    obtain ⟨f, hf⟩ : ∃ f : End K (w295602 n K), f = toLin' H - (k : K) • 1 := ⟨_, rfl⟩
    have st : S.map f ≤ S := by
      rw [hS, Submodule.map_iSup]
      exact iSup_mono fun j => Submodule.map_le_iff_le_comap.2 (End.mapsTo_maxGenEigenspace_of_comm
        (hf ▸ (Commute.refl _).sub_right ((Commute.one_right _).smul_right _)) _)
    obtain ⟨_, ⟨j, rfl⟩, w544947⟩ := (wellFounded_lt (α := w579530 n K)).has_min (Set.range fun j : ℕ => S.map (f ^ j)) ⟨_, 0, rfl⟩
    obtain ⟨u, mu, e⟩ := (eq_of_le_of_not_lt (show S.map (f ^ (j + 1)) ≤ S.map (f ^ j) by
      rw [pow_succ, End.mul_eq_comp, Submodule.map_comp]; exact Submodule.map_mono st) (w544947 _ ⟨j + 1, rfl⟩)).ge
      ⟨f v, by rw [hS, hf]; exact ih, rfl⟩
    rw [← sub_add_cancel v u]
    exact add_mem (Submodule.mem_iSup_of_mem k ((End.mem_maxGenEigenspace _ _ _).2 ⟨j + 1, by
      rw [← hf, map_sub, e, pow_succ, End.mul_apply, sub_self]⟩)) (hS ▸ mu)

theorem v545618 {J : w295602 n ℝ} (w513829 : J ∈ w715738 L) (r : v667774 L π π') {Z : w295602 n K} (m : π *ᵥ Z = Z) (nil : IsNilpotent (ad L K Z)) :
    ∃ h, ad L K h ∈ w768082 π π' ∧ ⨆ k, w654877 (ad L K h) k = ⊤ ∧ Z ∈ w654877 (ad L K h) 2 := by
  classical
  obtain ⟨z, hz⟩ := w476069.w473444.w933909 (w084195 w513829) nil
  obtain ⟨h, hh⟩ : ∃ h, h = ad L K Z *ᵥ ((-2 : K) • π *ᵥ z) := ⟨_, rfl⟩
  have c := (r.v430934 m).1
  have w512847 : ad L K h *ᵥ Z = (2 : K) • Z := by
    rw [w605519, hh, mulVec_smul, mulVec_smul, mulVec_mulVec z, c, mulVec_mulVec, ← mul_assoc, c, mul_assoc, ← mulVec_mulVec, hz, m,
      neg_smul, neg_neg]
  have li := r.v430934 (x := h) (hh ▸ r.w059037 c (by rw [mulVec_smul, r.pp]))
  obtain ⟨W, hW⟩ : ∃ W : ℤ → w579530 n K, W = fun k : ℤ => End.maxGenEigenspace (toLin' (ad L K h)) k := ⟨_, rfl⟩
  have top : ⨆ k, W k = ⊤ := eq_top_iff.2 fun v _ => hW ▸ w064354 (w652805 ((w343292 _ _).symm.trans (congrArg _ hh.symm))
    (by rw [← w343292, w512847, w758509]) nil v)
  have int := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (hW ▸ (End.independent_maxGenEigenspace _).comp Int.cast_injective) top
  obtain ⟨S, hS⟩ : ∃ S : w427199 n K, ∀ k, ∀ w ∈ W k, S *ᵥ w = (k : K) • w :=
    ⟨LinearMap.toMatrix' (DirectSum.toModule K ℤ _ (fun k => (k : K) • (W k).subtype) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) int).symm.toLinearMap), fun k w m => by
      rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_coe, (LinearEquiv.symm_apply_eq _).2
        (show w = _ from (DirectSum.coeLinearMap_lof W k ⟨w, m⟩).symm), DirectSum.toModule_lof]
      rfl⟩
  have ex : ∀ B C : w427199 n K, (∀ k, ∀ w ∈ W k, B *ᵥ w = C *ᵥ w) → B = C := fun B C e => ext_iff_mulVec.2 fun w =>
    (top.ge.trans (iSup_le (a := LinearMap.eqLocus B.mulVecLin C.mulVecLin) e)) (x := w) trivial
  have w059037 : ∀ i j, ∀ x ∈ W i, ∀ y ∈ W j, ad L K x *ᵥ y ∈ W (i + j) := fun i j x a y b => by
    letI := LT.w797567 L K; letI := LT.la L K
    rw [hW] at a b ⊢
    simp only [Int.cast_add]
    exact LieModule.lie_mem_maxGenEigenspace_toEnd (R := K) (x := h) a b
  have ev : ∀ (k : ℤ) w, ad L K h *ᵥ w = (k : K) • w → w ∈ W k := fun k w e => hW ▸ (End.mem_maxGenEigenspace _ _ _).2
    ⟨1, by rw [pow_one]; exact sub_eq_zero.2 e⟩
  obtain ⟨y, rfl⟩ := w492796 w513829 (δ := S) fun x => ex _ _ fun j w b => by
    have := ex (ad L K w * S) (S * ad L K w - (j : K) • ad L K w) fun i x a => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hS _ _ a, hS _ _ (w059037 j i w b x a), mulVec_smul, smul_mulVec, Int.cast_add,
        add_smul, add_sub_cancel_left]
    rw [w605519, mulVec_mulVec, this, sub_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hS _ _ b, w605519 w,
      mulVec_smul, smul_mulVec, w605519 w, mulVec_neg, smul_neg]
    abel
  refine ⟨y, ⟨ex _ _ fun k w a => ?_, ext_iff_mulVec.2 fun x => ?_⟩, eq_top_iff.2 (top.ge.trans (iSup_mono fun k w a =>
    w719129.2 (hS k w a))), w719129.2 (hS 2 Z (ev 2 Z (by rw [w512847, Int.cast_ofNat])))⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, hS k w a, mulVec_smul]
    refine hS k _ ?_
    rw [hW] at a ⊢
    exact End.mapsTo_maxGenEigenspace_of_comm (g := toLin' π) (LinearMap.ext fun x => by
      simp only [End.mul_apply, toLin'_apply, mulVec_mulVec, li.1]) _ a
  · rw [← mulVec_mulVec, hS 0 _ (ev 0 _ (by rw [mulVec_mulVec, li.2]; simp))]
    simp

open LieAlgebra LieSubalgebra LieModule in
theorem w616045 {𝔤 M : Type} [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] [AddCommGroup M] [Module K M] [LieRingModule 𝔤 M]
    [LieModule K 𝔤 M] [FiniteDimensional K M] (nd : ∀ y : 𝔤, (∀ z, traceForm K 𝔤 M y z = 0) → y = 0) (h : 𝔤) :
    ∃ a : 𝔤, (∀ b : 𝔤, ⁅a, ⁅a, b⁆⁆ = 0 → ⁅a, b⁆ = 0) ∧ ∀ b : 𝔤, ⁅a, b⁆ = 0 → (∃ k : ℕ, (LieAlgebra.ad K 𝔤 h ^ k) b = 0) ∧
      ∀ b' : 𝔤, ⁅a, b'⁆ = 0 → ⁅b, b'⁆ = 0 := by
  obtain ⟨_, ⟨x, le, rfl⟩, w544947⟩ := (wellFounded_lt (α := Submodule K 𝔤)).has_min
    {V | ∃ x, engel K x ≤ engel K h ∧ V = (engel K x).toSubmodule} ⟨_, h, le_rfl, rfl⟩
  haveI : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  haveI : LieRing.IsNilpotent (engel K x) := isNilpotent_of_forall_le_engel _ fun y hy =>
    engel_isBot_of_isMin (Cardinal.natCast_lt_aleph0.le.trans (Cardinal.aleph0_le_mk K)) (engel K x)
      ⟨engel K x, x, self_mem_engel _ _, rfl⟩ le_rfl (by
        rintro ⟨_, z, w333658, rfl⟩ hz
        have hz' : engel K z ≤ engel K x := hz
        have : (engel K z).toSubmodule = (engel K x).toSubmodule :=
          eq_of_le_of_not_lt hz' (w544947 _ ⟨z, hz'.trans le, rfl⟩)
        exact (LieSubalgebra.toSubmodule_injective this).ge) ⟨engel K y, y, hy, rfl⟩
  have w136914 : ∀ (k : ℕ) y z, (LieAlgebra.ad K 𝔤 x ^ k) y = 0 → traceForm K 𝔤 M y ((LieAlgebra.ad K 𝔤 x ^ k) z) = 0 := fun k => by
    induction k with
    | zero => intro y z e; rw [show y = 0 from e]; simp
    | succ k ih =>
      intro y z e
      rw [pow_succ', End.mul_apply, LieAlgebra.ad_apply, ← neg_eq_zero, ← traceForm_apply_lie_apply']
      exact ih _ _ (by rwa [pow_succ] at e)
  haveI : IsLieAbelian (engel K x) := isLieAbelian_of_ker_traceForm_eq_bot K (engel K x) M (eq_bot_iff.2 fun y hy =>
    Subtype.ext (nd y.1 fun z => by
      obtain ⟨k, hk⟩ := (mem_engel_iff _ _ _).1 y.2
      obtain ⟨j, c, le⟩ := ((LieAlgebra.ad K 𝔤 x).eventually_codisjoint_ker_pow_range_pow.and (Filter.eventually_ge_atTop k)).exists
      obtain ⟨p, mp, _, ⟨q, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (c.top_le (Submodule.mem_top (x := z)))
      rw [map_add, w136914 j _ _ (End.pow_map_zero_of_le le hk), add_zero]
      exact LinearMap.congr_fun hy ⟨p, (mem_engel_iff _ _ _).2 ⟨j, mp⟩⟩))
  have k : ∀ b : 𝔤, ⁅x, b⁆ = 0 → b ∈ engel K x := fun b e => (mem_engel_iff _ _ _).2 ⟨1, by simpa using e⟩
  exact ⟨x, fun b e => congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨x, self_mem_engel _ _⟩
    ⟨b, (mem_engel_iff _ _ _).2 ⟨2, by simpa [pow_two] using e⟩⟩), fun b e =>
    ⟨(mem_engel_iff _ _ _).1 (le (k b e)), fun b' e' =>
      congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨b, k b e⟩ ⟨b', k b' e'⟩)⟩⟩

theorem w280993 {V : w579530 n K} (s : Lie.Sub L V) (nd : ∀ y ∈ V, (∀ z ∈ V, y ⬝ᵥ w825663 L K *ᵥ z = 0) → y = 0) {h : w295602 n K} (m : h ∈ V) :
    ∃ a ∈ V, ∀ b ∈ V, (ad L K a *ᵥ ad L K a *ᵥ b = 0 → ad L K a *ᵥ b = 0) ∧ (ad L K a *ᵥ b = 0 → (∃ k : ℕ, ad L K h ^ k *ᵥ b = 0) ∧
      ∀ b' ∈ V, ad L K a *ᵥ b' = 0 → ad L K b *ᵥ b' = 0) := by
  letI := LT.w797567 L K; letI := LT.la L K
  let A : LieSubalgebra K (w295602 n K) := ⟨V, fun a b => s _ a _ b⟩
  obtain ⟨a, k, k'⟩ := w616045 (K := K) (𝔤 := A) (M := w295602 n K)
    (fun y e => Subtype.ext (nd y.1 y.2 fun z a => (LT.w660132 L K y.1 z).symm.trans (e ⟨z, a⟩))) ⟨h, m⟩
  have e : ∀ (j : ℕ) (b : A), ((LieAlgebra.ad K A ⟨h, m⟩ ^ j) b).1 = ad L K h ^ j *ᵥ b.1 := fun j b => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', pow_succ', ← mulVec_mulVec, ← ih]; rfl
  exact ⟨a.1, a.2, fun b w841755 => ⟨fun z => congrArg Subtype.val (k ⟨b, w841755⟩ (Subtype.ext z)), fun z =>
    ⟨(k' ⟨b, w841755⟩ (Subtype.ext z)).1.imp fun j hj => (e j ⟨b, w841755⟩).symm.trans (congrArg Subtype.val hj),
      fun b' mb' z' => congrArg Subtype.val ((k' ⟨b, w841755⟩ (Subtype.ext z)).2 ⟨b', mb'⟩ (Subtype.ext z'))⟩⟩⟩

end w581521.w248003.A

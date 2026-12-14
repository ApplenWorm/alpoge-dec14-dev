import P.M85434
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.G
open Matrix Complex w810138 Filter Topology
open w810138.w468798 (w154094 w919917)
open w810138.w527224 (w488775 w385141 w889322 w416691 w411305 w678029 w869456 w387423 w419497 v481252 w046834 v968609)
open w810138.w527224.G hiding v482476 v537254
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def w887573 (B : Submodule ℚ (w228282.w772616 g r ℚ)) : Sub r := Submodule.span ℚ {S | ∃ b ∈ B, ∃ b' ∈ B, S = w601501 b b'}
def w176804 (R : Type) [Field R] : w228282.w772616 g r R →ₗ[R] w228282.w772616 g r R →ₗ[R] w599178 r R := LinearMap.mk₂ R w601501
  (fun _ _ _ => by simp only [w601501, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun _ _ _ => by simp [w601501, smul_sub]) (fun _ _ _ => by simp only [w601501, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  fun _ _ _ => by simp [w601501, smul_sub]
theorem w147197 (c : ℚ) (p q : w228282.w772616 g r ℚ) : w601501 (c • p) q = c • w601501 p q := by simp [w601501, smul_sub]
theorem w220248 (c : ℚ) (p q : w228282.w772616 g r ℚ) : w601501 p (c • q) = c • w601501 p q := by simp [w601501, smul_sub]
theorem w797032 (p : w228282.w772616 g r ℚ) : w601501 p 0 = 0 := by simp [w601501]
theorem w378386.eq {m n : Type} {P a b : ℕ} {A B : Matrix m n ℚ} (h : w378386 (P ^ a) A) (hP : 2 ≤ P) (k : a ≤ b) (e : B = A) :
    w378386 (P ^ b) B := e ▸ h.up (Nat.pow_le_pow_right (by omega) k)
theorem w256880 {m n W : Type} [AddCommGroup W] [Module ℚ W] {U : Submodule ℚ (Matrix m n ℚ)} {N : ℕ} (h : w591806 U N)
    (f : Matrix m n ℚ →ₗ[ℚ] W) (K : Submodule ℚ W) (k : ∀ A ∈ U, w378386 N A → f A ∈ K) : ∀ A ∈ U, f A ∈ K := fun _ hA =>
  (Submodule.span_le (p := K.comap f)).2 (by rintro A ⟨a, b⟩; exact k A a b) (h hA)
theorem w196953.w951664 (F : w196953) {𝔨 : Lie g} {B : Submodule ℚ (w228282.w772616 g r ℚ)} (w881442 : w279396 𝔨 B (w887573 B)) {V : w228282.w772616 g r ℚ}
    {N P : ℕ} (w314287 : 0 < N) (hP : 2 ≤ P) (hn : Fintype.card (w613553 g) ≤ P) (hN : 2 * N * N ≤ P) (hV : w378386 (P ^ 1) V)
    (s1 : w591806 𝔨.toSubmodule N) (s2 : w591806 B N) {𝔫 : Lie (g + r)}
    (c : w810138.w773707 (v453658 1 ((N : ℚ)⁻¹ • V) 0) (w228282.mk false 𝔨 B (w887573 B)) 𝔫) : w591806 𝔫.toSubmodule (P ^ 10) := by
  obtain ⟨-, d, w160042, -⟩ := F.w586492 ((N : ℚ)⁻¹ • V) (c := 0) isSymm_zero
  generalize v453658 1 ((N : ℚ)⁻¹ • V) 0 = α at c d w160042
  obtain ⟨K, hK⟩ : ∃ K : Submodule ℚ (v460876 g ℚ × w228282.w772616 g r ℚ × w599178 r ℚ), ∀ a v S, (a, v, S) ∈ K ↔
      α * v602622 0 a v S * α⁻¹ ∈ Submodule.span ℚ {A | A ∈ 𝔫.toSubmodule ∧ w378386 (P ^ 10) A} :=
    ⟨Submodule.comap (LinearMap.mulRight ℚ α⁻¹ ∘ₗ LinearMap.mulLeft ℚ α ∘ₗ F.w906864 g r) _, fun _ _ _ => Submodule.mem_comap⟩
  have w966260 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w314287.ne'
  have h2 : 2 * N ≤ P := (Nat.le_mul_of_pos_right _ w314287).trans hN
  have h1 : N ≤ P ^ 1 := by rw [pow_one]; omega
  have w410163 : ∀ (t : ℚ) a (v : w228282.w772616 g r ℚ) S, t • v602622 0 a v S = v602622 0 (t • a) (t • v) (t • S) := fun t a v S =>
    ((F.w906864 g r).map_smul t (a, v, S)).symm
  have gen : ∀ a ∈ 𝔨, ∀ v ∈ B, ∀ S ∈ w887573 B, ∀ t : ℚ, t ≠ 0 → w378386 (P ^ 9) (t • a) →
      w378386 (P ^ 9) (t • (v - a * ((N : ℚ)⁻¹ • V : w228282.w772616 g r ℚ) : w228282.w772616 g r ℚ)) → w378386 (P ^ 9) (t • (S + w601501 ((N : ℚ)⁻¹ • V) v -
        (2 : ℚ)⁻¹ • w601501 ((N : ℚ)⁻¹ • V) (a * ((N : ℚ)⁻¹ • V : w228282.w772616 g r ℚ)))) → (a, v, S) ∈ K :=
    fun a ha v w573381 S hS t t0 w674330 w399631 w514551 => (hK _ _ _).2 ((Submodule.smul_mem_iff _ t0).1 (Submodule.subset_span
      ⟨𝔫.smul_mem t ((c _).1 ((F.mk_iff w881442 _).2 ⟨a, ha, v, w573381, S, hS, rfl⟩)),
        (w378386.v602622 hP hn w674330 w399631 w514551).eq hP (by omega) (by rw [w160042 a v S (w881442.1 a ha), w410163])⟩))
  have w456038 : ∀ a ∈ 𝔨, (a, 0, 0) ∈ K := w256880 s1 (LinearMap.inl ℚ _ _) K fun a ha i =>
    have i := i.up h1
    gen a ha 0 (zero_mem _) 0 (zero_mem _) (2 * N * N : ℕ) (by positivity) ((i.smul hN).eq hP (by omega) rfl)
      (((i.mul hn hV).smul h2).v480196.eq hP (by omega) (by
        rw [Matrix.mul_smul]; match_scalars; field_simp))
      (((hV.eq hP (by omega) rfl).w601501 hP hn (i.mul hn hV)).v480196.eq hP (by omega) (by
        rw [Matrix.mul_smul, w797032, w147197, w220248]; match_scalars; field_simp))
  have w475049 : ∀ v ∈ B, (0, v, 0) ∈ K := w256880 s2 (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) K fun v w573381 i =>
    have i := i.up h1
    gen 0 (zero_mem _) v w573381 0 (zero_mem _) N w966260 (by rw [smul_zero]; exact w416803)
      ((i.smul (c := N) (by omega)).eq hP (by omega) (by rw [Matrix.zero_mul, sub_zero]))
      ((hV.w601501 hP hn i).eq hP (by omega) (by rw [Matrix.zero_mul, w797032, w147197]; match_scalars; field_simp))
  have w303567 : ∀ S ∈ w887573 B, (0, 0, S) ∈ K := fun S hS =>
    (Submodule.span_le (p := K.comap (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _))).2 (by
      rintro _ ⟨b, hb, b', hb', rfl⟩
      exact w256880 s2 (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ (w176804 ℚ).flip b') K (fun b hb i =>
        w256880 s2 (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ w176804 ℚ b) K (fun b' hb' i' =>
          gen 0 (zero_mem _) 0 (zero_mem _) (w601501 b b') (Submodule.subset_span ⟨b, hb, b', hb', rfl⟩) 1 one_ne_zero
            (by rw [smul_zero]; exact w416803) (by rw [Matrix.zero_mul, sub_zero, smul_zero]; exact w416803)
            (((i.up h1).w601501 hP hn (i'.up h1)).eq hP (by omega) (by rw [Matrix.zero_mul, w797032]; simp))) b' hb') b hb) hS
  intro A hA
  obtain ⟨a, ha, v, w573381, S, hS, e⟩ := (F.mk_iff w881442 _).1 ((w976639 d c A).1 hA)
  have k := add_mem (add_mem (w456038 a ha) (w475049 v w573381)) (w303567 S hS)
  simp only [Prod.mk_add_mk, add_zero, zero_add] at k
  rw [hK, ← e, nonsing_inv_nonsing_inv _ d, ← mul_assoc, ← mul_assoc, mul_nonsing_inv _ d, one_mul, mul_assoc,
    mul_nonsing_inv _ d, mul_one] at k
  exact k

theorem w196953.w620992 (F : w196953) (w285968 : w129794) (w605206 : w537219) {T : w300491 (g + r)} (h : T ∈ w982834 g r) {𝔲 : Sub r} (u : w886607 𝔲) {𝔨 : Lie g}
    {B : Submodule ℚ (w228282.w772616 g r ℚ)} (w881442 : w279396 𝔨 B (w887573 B)) {ε : v460876 g ℝ} (e2 : εᵀ * J (Fin g) ℝ = J (Fin g) ℝ * ε)
    (w456038 : ∀ Y ∈ w398963 𝔨, ε * Y = Y) (w475049 : ∀ b ∈ w821985 ℝ B, ε * b = b) (w303567 : ∀ b ∈ B, v602622 0 0 b 0 ∈ w240665 (w941953 r) T)
    (w648164 : ε * w040329 (v918804 T) ∈ w398963 𝔨) (w573381 : ε * w340883 T ∈ w821985 ℝ B) (w247127 : w810138.v460018 𝔨 (v918804 T) ⊆ w810138.v460018 (w810138.v804134 (v918804 T)) (v918804 T))
    (w187560 : ∃ τ' ∈ w810138.v460018 𝔨 (v918804 T), τ' ≠ v918804 T) : w748053 𝔲 (w228282.mk false 𝔨 B (w887573 B)) T := by
  have cm : ∀ Y, w238469 Y → w238469 (ε * Y) → Y * ε = ε * Y := fun Y a b => by
    unfold w238469 at a b
    rw [transpose_mul] at b
    linear_combination (norm := noncomm_ring) J_squared (Fin g) ℝ * (Y * ε - ε * Y) - J (Fin g) ℝ * a * ε
      + J (Fin g) ℝ * b - J (Fin g) ℝ * Yᵀ * e2
  have w175595 := cm _ ((F.l1 g).1 (v918804 T) h.2).2.1 (w275349 w285968 w881442.1 w648164)
  have w824431 : ∀ Y ∈ w398963 𝔨, Y * ε = Y := fun Y hY =>
    (cm Y (w275349 w285968 w881442.1 hY) ((w456038 Y hY).symm ▸ w275349 w285968 w881442.1 hY)).trans (w456038 Y hY)
  have m := w305865 (K := ℝ) (U := 𝔨.toSubmodule) w881442.2.2.1
  have w831843 : w228282.w496948 (w228282.mk false 𝔨 B (w887573 B)) T := ((w605206 g r T h).2.1 _ _ _ w881442).2.2 ⟨⟨h.2, w881442.1, fun A hA => by
    convert w001658 (fun _ a _ b => w922871 a b) _ w648164 _ (w646576 hA) using 1
    linear_combination (norm := noncomm_ring) w175595 * toR A - w040329 (v918804 T) * w456038 _ (w646576 hA)
      + w824431 _ (w646576 hA) * w040329 (v918804 T)⟩, fun b hb => ⟨by
    have := m _ w648164 _ (w756336 hb)
    rwa [← w175595, Matrix.mul_assoc, w475049 _ (w756336 hb)] at this, by
    have e := w475049 _ (w756336 hb)
    have : w601501 (ε * w340883 T) (w292559 ℝ b) ∈ w821985 ℝ (w887573 B) := w983115 ((w176804 ℝ).flip (w292559 ℝ b)) _ (fun b' hb' => by
      have := w756336 (K := ℝ) (U := w887573 B) (Submodule.subset_span ⟨b', hb', b, hb, rfl⟩)
      rwa [w601501, w230349, w838420, w838420, w838420, w838420, w796599] at this) _ w573381
    rwa [w601501, transpose_mul, Matrix.mul_assoc _ εᵀ, e2, Matrix.mul_assoc (w340883 T)ᵀ, Matrix.mul_assoc _ ε, e,
      ← Matrix.mul_assoc (w340883 T)ᵀ, ← Matrix.mul_assoc _ ε, Matrix.mul_assoc _ _ ε, ← e2, ← Matrix.mul_assoc _ εᵀ,
      ← transpose_mul, e] at this⟩, fun a ha => by
    have := m _ (w646576 ha) _ w573381
    rwa [← Matrix.mul_assoc, w824431 _ (w646576 ha)] at this⟩
  refine ⟨w831843, fun x hx => ⟨hx.1, w121806 le_sup_left (w428124 F w285968 g r T _ _ _ w881442 w831843 le_rfl w303567 w247127 hx).2⟩, fun k => ?_⟩
  obtain ⟨τ', t1, t2⟩ := w187560
  obtain ⟨w223984, y2, w501625, w822701, -⟩ := (F.w894543 g r).2.1 τ' t1.1 (w340883 T) _ ((F.w894543 g r).1 T h).2.1
  have := (((w605206 g r T h).2.2.1 _ w831843.2.1 (w960584.2 fun A hA => by
    obtain ⟨a, ha, v, w573381, S, hS, rfl⟩ := (F.mk_iff w881442 _).1 hA
    refine (F.mk_iff w881442 _).2 ⟨0, zero_mem _, -v, neg_mem w573381, -((2 : ℚ) • S), neg_mem (Submodule.smul_mem _ _ hS), ?_⟩
    rw [v599993, F.w474558 _ _ _ _ _ _ w770359 (w881442.1 a ha)]
    simp [w601501])).2.2.2 w831843).2.1.ge ⟨w223984, by rwa [((F.m1 g r).2.2.2 false _ _ _ w881442).2.1, y2],
      by rw [w501625, sub_self]; exact zero_mem _, by rw [w822701, sub_self]; exact zero_mem _⟩
  have z : w769232 (w779923 (v749107 τ' (w340883 T) (w833695 T)) - w779923 T) = 0 := w983115 (U := (v482476 g 𝔲).toSubmodule) (w305029 ℂ) ⊥ (fun A hA => by
    obtain ⟨S, -, rfl⟩ := ((F.m1 g r).2.2.1 𝔲 A).1 hA
    change w292559 ℂ (w769232 (v602622 0 0 (0 : w228282.w772616 g r ℚ) S)) = 0
    rw [F.w913491, w884746]) _ (k this).2
  rw [w392626, F.w719554 w223984, F.w719554 h, y2, sub_eq_zero] at z
  exact t2 ((F.l1 g).2.1 t1.1 h.2 (Matrix.map_injective ofReal_injective z))

theorem w215042 (F : w196953) (w285968 : w129794) (w605206 : w537219) : w997940 := fun g r => by
  obtain ⟨c, hc⟩ := w876484 ((Fintype.card (w613553 g) + 2) ^ 10) (2 * 10)
  refine ⟨c, fun X 𝔲 u T h ⟨γ, N, hγ, hN, e, 𝔨, B, v₀, w314287, e1, e2, _, bv, sk, s1, s2, w456038, w475049, w648164, w573381, w247127, w187560⟩ => ?_⟩
  have m := (F.w280848 h hγ).1
  have ii := F.w226997 h hγ
  generalize v089970 γ.1 T = T₁ at w475049 w648164 w573381 w247127 w187560 m ii
  have w881442 : w279396 𝔨 B (w887573 B) := ⟨sk, fun S hS => w318180 S (Submodule.span_mono (by
      rintro _ ⟨b, -, b', -, rfl⟩; exact ((F.m1 g r).1 ℚ 0 0 0 0 0 b b' 0 0).2.2.2.1) hS),
    fun a ha => (w456038 a ha).2, fun b hb b' hb' => Submodule.subset_span ⟨b, hb, b', hb', rfl⟩⟩
  obtain ⟨p, d, w160042, w744651⟩ := F.w586492 ((N : ℚ)⁻¹ • v₀.map Int.cast) (c := 0) isSymm_zero
  obtain ⟨t1, t2, w823203, w748634⟩ := w744651 T₁ m
  obtain ⟨𝔫, c1⟩ := w652222 d (w228282.mk false 𝔨 B (w887573 B))
  obtain ⟨w557982, c2⟩ := w648601 γ⁻¹ 𝔫
  have w966260 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 w314287.ne'
  have un : ∀ {κ : Type} (b : Matrix (w613553 g) κ ℚ), v886128 e * b = N • b → ((N : ℝ)⁻¹ • w292559 ℝ (v886128 e)) * w292559 ℝ b - w292559 ℝ b = 0 :=
    fun b k => by
      rw [Matrix.smul_mul, ← w838420, k, ← Nat.cast_smul_eq_nsmul ℚ, w416185, Rat.cast_natCast, smul_smul,
        inv_mul_cancel₀ w966260, one_smul, sub_self]
  have w780697 : ∀ b ∈ w821985 ℝ B, ((N : ℝ)⁻¹ • w292559 ℝ (v886128 e)) * b = b := fun b hb =>
    sub_eq_zero.1 (w983115 (w250711 _ - LinearMap.id) ⊥ (fun b hb => un b (w475049 b hb).1) b hb)
  have i0 := F.w620992 w285968 w605206 t1 u w881442 (ε := (N : ℝ)⁻¹ • w292559 ℝ (v886128 e)) (by
      have := congrArg (fun M => w292559 ℝ (v886128 M)) e2
      simp only [w527224.G.w231131, w838420, show v886128 (J (Fin g) ℤ) = J (Fin g) ℚ by
        ext (i | i) (j | j) <;> simp [v886128, J, one_apply], w796599] at this
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this)
    (fun Y hY => sub_eq_zero.1 (w134771 (w250711 _ - LinearMap.id) ⊥ (fun b hb => un b (w456038 b hb).1) Y hY)) w780697
    (fun b hb => by
      rw [(F.w399601 g r _ p).2.2.1 _ _ t1, t2, w160042 _ _ _ w770359]
      have := add_mem (w475049 b hb).2 (LieSubalgebra.smul_mem _ 1 ((le_sup_right : w228282.v482476 g _ ≤ w240665 (w941953 r) T₁)
        (((F.m1 g r).2.2.1 _ _).2 ⟨_, Submodule.subset_span
          ((F.m1 g r).1 ℚ 0 0 0 0 0 ((N : ℚ)⁻¹ • v₀.map Int.cast) b 0 0).2.2.2.1, rfl⟩)))
      rw [F.w244611] at this
      generalize (N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) = b₀ at this ⊢
      simpa [show w601501 b₀ 0 = 0 by simp [w601501]] using this)
    (by rw [w823203, smul_mul_assoc]; exact Submodule.smul_mem _ _ w648164) (by
      have k := Submodule.smul_mem _ (N : ℝ)⁻¹ w573381
      have k' := sub_eq_zero.1 (un (v886128 e) (by
        rw [← w527224.G.w231131, e1]; exact map_nsmul (Int.castRingHom ℚ).mapMatrix N e))
      rw [← w780697 _ k, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, show toR (v886128 e) = w292559 ℝ (v886128 e) from rfl, k',
        smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_sub] at k
      rw [w748634]
      convert k using 3
      ext; simp [w343542]) (w823203 ▸ w247127) (w823203 ▸ w187560)
  have w674330 := F.w927897 (F.w837989 (w208700 hγ)) c2 (F.w927897 p c1 i0)
  rw [t2, ← F.w411693, ii] at w674330
  have sp := F.w951664 w881442 (P := (Fintype.card (w613553 g) + 2) * (N + 2) ^ 2) w314287 (by nlinarith [Nat.zero_le (Fintype.card (w613553 g) * (N + 2) ^ 2)])
    ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
    (by nlinarith [Nat.zero_le (Fintype.card (w613553 g) * (N + 2) ^ 2)])
    (w378386.up (a := N ^ 2) ⟨v₀, w507898.1 (by exact_mod_cast bv), rfl⟩
      (by nlinarith [Nat.zero_le (Fintype.card (w613553 g) * (N + 2) ^ 2)])) s1 s2 c1
  refine ⟨w557982, w674330.1, w674330.2.1, w674330.2.2, (F.v159054 (w208700 hγ) c2).1 _ (w813017 ⟨1, w893815, sp.trans (Submodule.span_mono
    fun A ⟨a, Z, w617143, w020316⟩ => ⟨a, Z, w617143, w020316.trans (w903492 A).symm⟩)⟩ (Nat.le_floor ?_))⟩
  rw [mul_pow, ← pow_mul]
  refine (Nat.cast_le.2 (hc N)).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith) c

end w228282.w642562.G

import P.M09467
import P.M51670
set_option autoImplicit false
noncomputable section
namespace w228282.w580425
open Matrix Complex w810138 NumberField
open w228282.w642562 (w870640 w958879 w851393 w022064 w886607 w775760 w903345 w908730 w997940 w794536 v019152 w941953 ht w654877 w337852 w521768 w703009 w860403 w930260 w704813 v261831 w892880 w693447)
open w228282.w205746 (w816339 w236842 Ext v998734 w524528 w502376 w362267 w707241)
open w228282.w642562.G (w292559 w756336 w983115 w838420 w416185 w230349 w796599 w249103 w922871 w887573 w378386 w748053 w196953 w250711 w566685 w863697)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

structure w873598 (N : ℕ) (ε : v460876 g ℚ) (𝔨 : Lie g) (B : Submodule ℚ (w228282.w772616 g r ℚ)) (T : w300491 (g + r)) : Prop where
  adj : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε
  w881442 : w279396 𝔨 B (w887573 B)
  s1 : w591806 𝔨.toSubmodule N
  s2 : w591806 B N
  w456038 : ∀ a ∈ 𝔨, ε * a = a
  w475049 : ∀ b ∈ B, ε * b = b
  w648164 : w292559 ℝ ε * w040329 (v918804 T) ∈ w398963 𝔨
  w573381 : w292559 ℝ ε * w340883 T ∈ w821985 ℝ B
  w620992 : w748053 ⊥ (mk false 𝔨 B (w887573 B)) T

theorem w548477 {m n : Type} [Fintype m] {U : Submodule ℚ (Matrix m n ℚ)} {ε : Matrix m m ℚ} (h : ∀ b ∈ U, ε * b = b) :
    ∀ Y ∈ w821985 ℝ U, w292559 ℝ ε * Y = Y := fun _ y => LinearMap.eqOn_span (f := w250711 (w292559 ℝ ε)) (g := LinearMap.id) (by
  rintro _ ⟨b, hb, rfl⟩; exact (w838420 ε b).symm.trans (congrArg (w292559 ℝ) (h b hb))) y
theorem w361111 (E : Ext) (F : w196953) {N : ℕ} {T : w300491 (g + r)} (m : T ∈ w982834 g r) (h : w642562.v468098 N T) :
    ∃ β ε 𝔨 B, v879467 β ∧ w962158 (2 * N * N) β ∧ w943200 (N ^ 2) ε ∧ ε * ε = ε ∧ ε ≠ 0 ∧ w873598 N ε 𝔨 B (w913766 β T) := by
  obtain ⟨e, 𝔨, B, v₀, w314287, e1, e2, be, -, sk, s1, s2, w456038, w475049, w648164, w573381, w247127, w187560⟩ := h
  have w881442 : w279396 𝔨 B (w887573 B) := ⟨sk, fun S hS => w642562.G.w318180 S (Submodule.span_mono (by
      rintro _ ⟨b, -, b', -, rfl⟩; exact ((F.m1 g r).1 ℚ 0 0 0 0 0 b b' 0 0).2.2.2.1) hS),
    fun a ha => (w456038 a ha).2, fun b hb b' hb' => Submodule.subset_span ⟨b, hb, b', hb', rfl⟩⟩
  obtain ⟨p, d, w160042, w744651⟩ := F.w586492 ((N : ℚ)⁻¹ • v₀.map Int.cast) (c := 0) isSymm_zero
  obtain ⟨t1, t2, w823203, w748634⟩ := w744651 T m
  have w966260 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w314287.ne'
  have un : ∀ {κ : Type} (b : Matrix (w613553 g) κ ℚ), v886128 e * b = N • b → ((N : ℚ)⁻¹ • v886128 e) * b = b := fun b k => by
    rw [Matrix.smul_mul, k, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ w966260]
  have w221971 : ((N : ℚ)⁻¹ • v886128 e) * ((N : ℚ)⁻¹ • v886128 e) = (N : ℚ)⁻¹ • v886128 e := by
    rw [Matrix.mul_smul, un (v886128 e) (by rw [← w047994.w231131, e1]; exact map_nsmul (Int.castRingHom ℚ).mapMatrix N e)]
  have ad : ((N : ℚ)⁻¹ • v886128 e)ᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ((N : ℚ)⁻¹ • v886128 e) := by
    have := congrArg v886128 e2
    rw [w047994.w231131, w047994.w231131, show v886128 (J (Fin g) ℤ) = J (Fin g) ℚ from map_J (Fin g) (Int.castRingHom ℚ)] at this
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this
  have w942729 : w943200 (N ^ 2) ((N : ℚ)⁻¹ • v886128 e) := ⟨N, e, w314287, Nat.le_self_pow two_ne_zero N,
    w642562.G.w507898.1 (by exact_mod_cast be), (smul_inv_smul₀ w966260 _).symm⟩
  have w630743 : w292559 ℝ ((N : ℚ)⁻¹ • v886128 e) * w040329 (v918804 T) ∈ w398963 𝔨 := by
    rw [w416185, smul_mul_assoc]; exact Submodule.smul_mem _ _ w648164
  have v1 : w292559 ℝ ((N : ℚ)⁻¹ • v886128 e) * w340883 T - w343542 ((N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ)) ∈ w821985 ℝ B := by
    convert Submodule.smul_mem _ (((N : ℚ)⁻¹ : ℚ) : ℝ) w573381 using 1
    rw [w416185, smul_sub, Matrix.smul_mul]
    congr 1
    ext; simp [w343542]
  have w747348 := fun a ha => un a (w456038 a ha).1
  have w583709 := fun a ha => un a (w475049 a ha).1
  generalize (N : ℚ)⁻¹ • v886128 e = ε at w221971 ad w942729 w630743 v1 w747348 w583709
  have u1 : ∀ Y ∈ w398963 𝔨, w292559 ℝ ε * Y = Y := w548477 (U := 𝔨.toSubmodule) w747348
  have w780697 : ∀ b ∈ w821985 ℝ B, w292559 ℝ ε * b = b := w548477 w583709
  have v2 : w292559 ℝ ε * w340883 (w913766 (v453658 1 ((N : ℚ)⁻¹ • v₀.map Int.cast) 0)⁻¹ T) ∈ w821985 ℝ B := by
    rwa [← w780697 _ v1, Matrix.mul_sub, ← Matrix.mul_assoc, ← w838420, w221971, ← Matrix.mul_sub, ← w748634] at v1
  refine ⟨_, ε, 𝔨, B, (F.w399601 g r _ p).1, (w407195 (w799544 w314287) (by simpa using (w962158.int v₀).v964276 w314287) (w822609 w314287)).v308409 p.1,
    w942729, w221971, fun z => ?_, ad, w881442, s1, s2, w747348, w583709, w823203.symm ▸ w630743, v2, F.w620992 E.fr.w229907 E.w222759.2.2.2.2.2.2 t1
      (fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero) w881442 (ε := w292559 ℝ ε) (by
        have := congrArg (w292559 ℝ) ad
        rwa [w838420, w838420, w796599] at this) u1 w780697 (fun b hb => ?_) (w823203.symm ▸ w630743) v2 (w823203 ▸ w247127) (w823203 ▸ w187560)⟩
  · obtain ⟨τ', x, y⟩ := w187560
    have := u1 _ x.2
    rw [z, w642562.G.w884746, zero_mul] at this
    exact y ((F.l1 g).2.1 x.1 m.2 (sub_eq_zero.1 this.symm))
  · rw [(F.w399601 g r _ p).2.2.1 _ _ t1, t2, w160042 _ _ _ w642562.G.w770359]
    have := add_mem (w475049 b hb).2 (LieSubalgebra.smul_mem _ 1 ((le_sup_right : w228282.v482476 g _ ≤ w240665 (w941953 r) T)
      (((F.m1 g r).2.2.1 _ _).2 ⟨_, Submodule.subset_span
        ((F.m1 g r).1 ℚ 0 0 0 0 0 ((N : ℚ)⁻¹ • v₀.map Int.cast) b 0 0).2.2.2.1, rfl⟩)))
    rw [F.w244611] at this
    generalize (N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) = b₀ at this ⊢
    simpa [show w601501 b₀ 0 = 0 by simp [w601501]] using this

theorem w200442 {m n m' n' : Type} (φ : Matrix m n ℚ →ₗ[ℚ] Matrix m' n' ℚ) {U : Submodule ℚ (Matrix m n ℚ)}
    {V : Submodule ℚ (Matrix m' n' ℚ)} {N K : ℕ} (h : w591806 U N) (e : ∀ x, x ∈ V ↔ ∃ a ∈ U, φ a = x) {t : ℚ} (t0 : t ≠ 0)
    (b : ∀ a, w378386 N a → w378386 K (t • φ a)) : w591806 V K := fun x hx => by
  obtain ⟨a, ha, rfl⟩ := (e x).1 hx
  refine w590988 φ (fun y z => (Submodule.smul_mem_iff _ t0).1 (Submodule.subset_span ?_)) (h ha)
  exact ⟨V.smul_mem t ((e _).2 ⟨y, z.1, rfl⟩), b y z.2⟩
theorem w782398 {R : Type} [CommRing R] {ε Y : v460876 g R} (e : εᵀ * J (Fin g) R = J (Fin g) R * ε) (a : w238469 Y)
    (b : w238469 (ε * Y)) : Y * ε = ε * Y := by
  unfold w238469 at a b
  rw [transpose_mul] at b
  linear_combination (norm := noncomm_ring) J_squared (Fin g) R * (Y * ε - ε * Y) - J (Fin g) R * a * ε
    + J (Fin g) R * b - J (Fin g) R * Yᵀ * e

theorem w661920 (E : Ext) (F : w196953) (hD : w557457) {N P D : ℕ} {ε α : v460876 (g₀ + g₁) ℚ} {𝔨 B} {T : w300491 ((g₀ + g₁) + r)}
    (C : w873598 N ε 𝔨 B T) (s : α ∈ symplecticGroup (Fin (g₀ + g₁)) ℚ) (e : α * ε = up (Fin.natAdd g₀) 1 * α) (w109557 : 0 < D)
    (hα : w378386 (P ^ 1) ((D : ℚ) • α)) (w260135 : 2 ≤ P) (hn : Fintype.card (w613553 (g₀ + g₁)) ≤ P) (hN : N ≤ P ^ 1) :
    ∃ T₀ ∈ w982834 g₀ r, ∃ T₁ ∈ w982834 g₁ r, ∃ w132848 B₁, w913766 (v453658 α 0 0) T = w398810 T₀ T₁ ∧ w632594 (P ^ 9) w132848 B₁ (w887573 B) ∧
      w810138.w668408 w132848 (v918804 T₁) ∧ w340883 T₁ ∈ w821985 ℝ B₁ ∧ w293591 w132848 B₁ (w887573 B) (w398810 T₀ T₁) := by
  have hh := Fin.natAdd_injective g₁ g₀
  have m := C.w620992.1.1
  have d := SymplecticGroup.symplectic_det s
  have u : ∀ {a b : ℕ}, a ≤ b → P ^ a ≤ P ^ b := Nat.pow_le_pow_right (by omega)
  have D1 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w109557.ne'
  have ii : w378386 (P ^ 0) (v133105 ℚ (@Fin.natAdd g₁ g₀)) := ⟨v133105 ℤ _, fun x y => by
    simp only [v133105, submatrix_apply, one_apply]; split_ifs <;> simp, w143972 (Int.castRingHom ℚ) _⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Matrix (w613553 g₁) (w613553 (g₀ + g₁)) ℚ, (v133105 ℚ (@Fin.natAdd g₁ g₀))ᵀ * α = ψ := ⟨_, rfl⟩
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : Matrix (w613553 (g₀ + g₁)) (w613553 g₁) ℚ, α⁻¹ * v133105 ℚ (@Fin.natAdd g₁ g₀) = ψ' := ⟨_, rfl⟩
  have w674330 : w378386 (P ^ 2) ((D : ℚ) • ψ) := by rw [← hψ, ← Matrix.mul_smul]; exact ii.v159054.mul hn hα
  have w399631 : w378386 (P ^ 4) ((D : ℚ) • ψ') := by
    have := ((w863697.v480196.mul hn hα.v159054).mul hn w863697).mul hn ii
    rwa [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, ← SymplecticGroup.inv_eq_symplectic_inv _ s,
      hψ'] at this
  have w042049 : v133105 ℚ (@Fin.natAdd g₁ g₀) * ψ = α * ε := by rw [e, ← hψ, up, Matrix.mul_one, Matrix.mul_assoc]
  have p1 : ψ' * ψ = ε := by rw [← hψ', Matrix.mul_assoc, w042049, nonsing_inv_mul_cancel_left _ _ d]
  have p2 : ψ * ε = ψ := by
    nth_rewrite 1 [← hψ]
    rw [Matrix.mul_assoc, ← w042049, ← Matrix.mul_assoc, w344922 hh, Matrix.one_mul]
  have w182631 : ψ' * (v133105 ℚ (@Fin.natAdd g₁ g₀))ᵀ = ε * α⁻¹ := by
    rw [← p1, ← hψ, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ d, Matrix.mul_one]
  have w682313 : ψᵀ * J (Fin g₁) ℚ = J (Fin (g₀ + g₁)) ℚ * ψ' := by
    rw [← hψ, ← hψ', transpose_mul, transpose_transpose, Matrix.mul_assoc, ← w241379, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    nth_rewrite 2 [← SymplecticGroup.mem_iff'.1 s]
    rw [mul_nonsing_inv_cancel_right _ _ d]
  have w734003 : J (Fin g₁) ℚ * ψ = ψ'ᵀ * J (Fin (g₀ + g₁)) ℚ := by simpa [J_transpose] using congrArg transpose w682313
  have w824431 : ∀ a ∈ 𝔨, a * ε = a := fun a h =>
    (w782398 C.adj (C.w881442.1 a h) ((C.w456038 a h).symm ▸ C.w881442.1 a h)).trans (C.w456038 a h)
  have mm : ∀ {κ : Type} (a : v460876 (g₀ + g₁) ℚ) (x : Matrix (w613553 (g₀ + g₁)) κ ℚ), ε * x = x →
      ψ * a * ψ' * (ψ * x) = ψ * (a * x) := fun a x h => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ψ', p1, h, Matrix.mul_assoc]
  obtain ⟨w132848, w720494⟩ : ∃ w132848 : Lie g₁, ∀ x, x ∈ w132848 ↔ ∃ a ∈ 𝔨, ψ * a * ψ' = x :=
    ⟨w249103 _ ⟨0, zero_mem _, by simp⟩
      (by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, add_mem x y, by rw [Matrix.mul_add, Matrix.add_mul]⟩)
      (by rintro c _ ⟨a, x, rfl⟩; exact ⟨_, 𝔨.smul_mem c x, by rw [Matrix.mul_smul, Matrix.smul_mul]⟩)
      (by
        rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩
        refine ⟨_, w922871 x y, ?_⟩
        rw [← Matrix.mul_assoc _ (ψ * b), ← Matrix.mul_assoc _ (ψ * a), mm a b (C.w456038 b y), mm b a (C.w456038 a x),
          Matrix.mul_sub, Matrix.sub_mul]), fun _ => Iff.rfl⟩
  have w128421 : ∀ b ∈ B, ∀ b' : w228282.w772616 (g₀ + g₁) r ℚ, (ψ * b')ᵀ * J (Fin g₁) ℚ * (ψ * b) = b'ᵀ * J (Fin (g₀ + g₁)) ℚ * b :=
    fun b h b' => by
    rw [transpose_mul, Matrix.mul_assoc b'ᵀ, w682313, ← Matrix.mul_assoc b'ᵀ, Matrix.mul_assoc, ← Matrix.mul_assoc ψ', p1,
      C.w475049 b h]
  have w881442 : w279396 w132848 (B.map (w250711 ψ)) (w887573 B) := ⟨fun x h => by
      obtain ⟨a, y, rfl⟩ := (w720494 x).1 h
      have := congrArg (ψ'ᵀ * · * ψ') (C.w881442.1 a y)
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at this
      rw [w238469, transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, w682313, ← Matrix.mul_assoc (J _ ℚ),
        ← Matrix.mul_assoc (J _ ℚ), w734003]
      simpa only [Matrix.mul_assoc] using this, C.w881442.2.1, fun x h _ ⟨b, y, z⟩ => by
      obtain ⟨a, w, rfl⟩ := (w720494 x).1 h
      exact ⟨_, C.w881442.2.2.1 a w b y, z ▸ (mm a b (C.w475049 b y)).symm⟩, by
      rintro _ ⟨b, x, rfl⟩ _ ⟨b', y, rfl⟩
      exact Submodule.subset_span ⟨b, x, b', y, congrArg₂ _ (w128421 b x b') (w128421 b' y b)⟩⟩
  obtain ⟨a1, a2, a3, -⟩ := w828416 E s (0 : w228282.w772616 _ r ℚ) isSymm_zero m
  have w136914 : w292559 ℝ α⁻¹ * w292559 ℝ α = 1 := by rw [← w838420, nonsing_inv_mul _ d, w642562.G.w911321]
  have w690011 : w040329 (v918804 (w913766 (v453658 α 0 0) T)) = w292559 ℝ α * w040329 (v918804 T) * w292559 ℝ α⁻¹ := by
    rw [a2, (((F.w079641 _).2.2.2 α s).2 (v918804 T) m.2).2.1, ← inv_eq_left_inv w136914]; rfl
  have ir : w292559 ℝ (v133105 ℚ (@Fin.natAdd g₁ g₀)) = v133105 ℝ (@Fin.natAdd g₁ g₀) := w143972 (Rat.castHom ℝ) _
  have w087246 : (v133105 ℝ (@Fin.natAdd g₁ g₀))ᵀ * w292559 ℝ α = w292559 ℝ ψ * w292559 ℝ ε := by rw [← w838420, p2, ← hψ, w838420, ← ir]; rfl
  obtain ⟨T₀, m₀, T₁, m₁, eT⟩ := (hD g₀ g₁ r).2 _ a1 (by
    have x : up (Fin.natAdd g₀) (1 : v460876 g₁ ℝ) = w292559 ℝ α * w292559 ℝ ε * w292559 ℝ α⁻¹ := by
      rw [← w838420, ← w838420, e, mul_nonsing_inv_cancel_right _ _ d]
      exact ((w383175 (Rat.castHom ℝ) 1).trans (congrArg _ w642562.G.w911321)).symm
    have y := w782398 (ε := w292559 ℝ ε) (by
      have := congrArg (w292559 ℝ) C.adj
      rwa [w838420, w838420, w796599] at this) ((F.l1 _).1 (v918804 T) m.2).2.1 (w527224.G.w275349 E.fr.w229907 C.w881442.1 C.w648164)
    rw [w690011, x]
    linear_combination (norm := noncomm_ring) w292559 ℝ α * w040329 (v918804 T) * w136914 * w292559 ℝ ε * w292559 ℝ α⁻¹ + w292559 ℝ α * y * w292559 ℝ α⁻¹
      - w292559 ℝ α * w292559 ℝ ε * w136914 * w040329 (v918804 T) * w292559 ℝ α⁻¹)
  obtain ⟨-, c1, c2, -⟩ := (hD g₀ g₁ r).1 _ m₀ _ m₁
  replace c2 : w340883 (w398810 T₀ T₁) = v133105 ℝ (@Fin.castAdd g₀ g₁) * w340883 T₀ + v133105 ℝ (@Fin.natAdd g₁ g₀) * w340883 T₁ := c2
  have w732350 := w418196 (R := ℝ) fun (x : Fin g₁) (y : Fin g₀) => (w134549 y x).symm
  refine ⟨T₀, m₀, T₁, m₁, w132848, _, eT, ⟨w881442, w200442 (w566685 ψ' ∘ₗ w250711 ψ) C.s1 w720494 (mul_ne_zero D1 D1) fun a h => ?_,
    w200442 (w250711 ψ) C.s2 (fun _ => Iff.rfl) D1 fun a h => ?_, fun S h => w590988 .id ?_ h⟩, ⟨m₁.2, w881442.1, ?_⟩, ?_,
    fun X x => ⟨x.1, ?_⟩⟩
  · have := (w674330.mul hn (h.up hN)).mul hn w399631
    rwa [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at this
  · have := (w674330.mul hn (h.up hN)).up (u (show _ ≤ 9 by omega))
    rwa [Matrix.smul_mul] at this
  · rintro _ ⟨b, x, b', y, rfl⟩
    change (w176804 ℚ).flip b' b ∈ _
    refine w590988 _ (fun b z => ?_) (C.s2 x)
    change w176804 ℚ b b' ∈ _
    refine w590988 _ (fun b' z' => Submodule.subset_span ?_) (C.s2 y)
    exact ⟨Submodule.subset_span ⟨b, z.1, b', z'.1, rfl⟩, ((w378386.up z.2 hN).w601501 w260135 hn (w378386.up z'.2 hN)).up (u (by omega))⟩
  · have := congrArg ((v133105 ℝ (@Fin.natAdd g₁ g₀))ᵀ * · * v133105 ℝ (@Fin.natAdd g₁ g₀)) (c1.symm.trans (eT ▸ w690011))
    beta_reduce at this
    rw [Matrix.mul_add, Matrix.add_mul, w922456 hh, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w732350, Matrix.zero_mul,
      Matrix.zero_mul, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w087246, Matrix.mul_assoc, ← ir,
      ← w838420 α⁻¹, hψ', Matrix.mul_assoc (w292559 ℝ ψ) (w292559 ℝ ε)] at this
    rw [this]
    exact w983115 (U := 𝔨.toSubmodule) (w566685 (w292559 ℝ ψ') ∘ₗ w250711 (w292559 ℝ ψ)) (w821985 ℝ w132848.toSubmodule) (fun a h => by
      have := w756336 (K := ℝ) (U := w132848.toSubmodule) ((w720494 _).2 ⟨a, h, rfl⟩)
      rwa [w838420, w838420] at this) _ C.w648164
  · have := congrArg ((v133105 ℝ (@Fin.natAdd g₁ g₀))ᵀ * ·) (c2.symm.trans (eT ▸ a3))
    beta_reduce at this
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w732350, w344922 hh, Matrix.zero_mul, zero_add, Matrix.one_mul,
      show w343542 (0 : w228282.w772616 _ r ℚ) = 0 from w642562.G.w884746, add_zero, ← Matrix.mul_assoc, show toR α = w292559 ℝ α from rfl, w087246,
      Matrix.mul_assoc] at this
    rw [this]
    exact w983115 (w250711 (w292559 ℝ ψ)) _ (fun a h => by
      have := w756336 (K := ℝ) (U := B.map (w250711 ψ)) (A := ψ * a) ⟨a, h, rfl⟩
      rwa [w838420] at this) _ C.w573381
  · have p := w679962 E s (0 : w228282.w772616 _ r ℚ) isSymm_zero
    obtain ⟨𝔫, c⟩ := w642562.G.w652222 (SymplecticGroup.symplectic_det p.1) (mk false 𝔨 B (w887573 B))
    have i := (F.w927897 p c C.w620992).2.1
    rw [eT] at i
    refine w819045 (sup_le le_rfl fun A h => ?_) (i ⟨x.1, w819045 (fun A h => ?_) x.2⟩).2
    · obtain ⟨S, y, rfl⟩ := (w933283 E).1 h
      rw [(Submodule.mem_bot ℚ).1 y, w315849 E.w222759.1]
      exact zero_mem _
    · obtain ⟨_, y, rfl⟩ := (w651348 (w510709 hh)).1 h
      obtain ⟨_, w223984, _, ⟨v, y2, rfl⟩, S, w501625, rfl⟩ := (w048193 E w881442).1 y
      obtain ⟨a, w822701, rfl⟩ := (w720494 _).1 w223984
      have := (c _).1 ((w048193 E C.w881442).2 ⟨a, w822701, v, y2, S, w501625, rfl⟩)
      rw [w580742 E s 0 isSymm_zero 0 (C.w881442.1 a w822701)] at this
      change up _ (v602622 0 _ (ψ * v) S) ∈ _
      rw [w865639, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w042049, Matrix.mul_assoc _ ψ', w182631,
        Matrix.mul_assoc α ε a, C.w456038 a w822701, Matrix.mul_assoc α ε v, C.w475049 v y2, ← Matrix.mul_assoc, Matrix.mul_assoc α a ε,
        w824431 a w822701]
      simpa [w601501] using this

theorem w987672 (w475316 : w149117) (w021248 : w363719) : w573199 := by
  intro E hS _ hD _ g r
  have F : w196953 := ⟨E.fr.w831488, E.fr.hL2, E.w222759.1, E.w222759.2.1, E.w222759.2.2.1, E.w222759.2.2.2.1, E.w222759.2.2.2.2.1, E.w222759.2.2.2.2.2.1, w475316, w021248⟩
  obtain ⟨cS, hS⟩ := hS g
  have w462872 := (((w682678.const (Fintype.card (w613553 g))).add w682678.v224196).add (((w682678.v011996.pow 2).add w682678.v224196).pow cS)).add w682678.v011996
  obtain ⟨c, hc⟩ := (w462872.pow 9).add (((w682678.v224196.mul w462872).mul w462872).mul ((w682678.v224196.mul w682678.v011996).mul w682678.v011996))
  refine ⟨c, fun X T m ⟨γ, N, hγ, hN, w130284⟩ => ?_⟩
  obtain ⟨β, ε, 𝔨, B, pβ, w488982, w942729, w221971, e0, C⟩ := w361111 E F (F.w280848 m hγ).1 w130284
  obtain ⟨k, w835748, α, s, ⟨D, A, w109557, w957154, w427540, eA⟩, e⟩ := hS _ ε w942729 w221971 C.adj
  obtain ⟨g₁, rfl⟩ := Nat.exists_eq_add_of_le w835748
  have dg : (diagonal fun i : w613553 (k + g₁) => if k ≤ ((Sum.elim id id i : Fin (k + g₁)) : ℕ) then (1 : ℚ) else 0) =
      up (Fin.natAdd k) 1 := by
    rw [← Matrix.mul_one (diagonal _), ← w335025 k g₁, mul_add, w884026 (w902367 _ _), w884026 (w902367 _ _), mul_one,
      mul_one]
    refine (congrArg₂ _ ((congrArg _ ?_).trans w972818) (congrArg _ ?_)).trans (zero_add _)
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_neg a.isLt.not_ge))).trans diagonal_zero
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_pos (Nat.le_add_right _ _)))).trans diagonal_one
  rw [dg] at e
  obtain ⟨P, hP⟩ : ∃ P, Fintype.card (w613553 (k + g₁)) + 2 + (N ^ 2 + 2) ^ cS + N = P := ⟨_, rfl⟩
  obtain ⟨T₀, m₀, T₁, m₁, w132848, B₁, eT, t, r1⟩ := w661920 E F hD (P := P) C s e w109557
    (w378386.up (show w378386 ((N ^ 2 + 2) ^ cS) _ from ⟨A, w427540, eA⟩) (by rw [pow_one]; omega)) (by omega) (by omega)
    (by rw [pow_one]; omega)
  have p := w679962 E s (0 : w228282.w772616 _ r ℚ) isSymm_zero
  refine ⟨k, g₁, P ^ 9 + 2 * P * P * (2 * N * N), rfl, Nat.pos_of_ne_zero fun z => e0 ?_, ?_, v453658 α 0 0 * β * v886128 γ.1,
    _, T₀, m₀, T₁, m₁, w132848, B₁, _, w504112 (w504112 p pβ) (F.w837989 hγ),
    ((w407195 ⟨w109557, A, eA⟩ (w822609 w109557) (w822609 w109557)).mul w488982).mul (w962158.int γ.1), ?_, ?_, w064372 t (Nat.le_add_right _ _), r1⟩
  · subst z
    rw [Subsingleton.elim (1 : v460876 0 ℚ) 0, w972818, zero_mul] at e
    rw [← nonsing_inv_mul_cancel_left _ ε (SymplecticGroup.symplectic_det s), e, mul_zero]
  · have w314287 := Nat.cast_nonneg (α := ℝ) N
    refine le_trans ?_ ((hc (N + 2) (by linarith)).2.trans (pow_le_pow_left₀ (by linarith) (by linarith) c))
    have : (N : ℝ) ≤ N + 2 := by linarith
    generalize (N : ℝ) + 2 = W at this
    have w492572 := w314287.trans this
    rw [← hP]
    push_cast
    gcongr
  · have : D ≤ P := by omega
    rw [mul_one]
    exact le_add_left (by gcongr)
  · change w913766 _ T = _
    rw [((F.w258653 _ r T m).2.2.2 _ (F.w837989 hγ)).2.2 _ (w504112 p pβ), ← F.w411693,
      ((F.w258653 _ r _ (F.w280848 m hγ).1).2.2.2 _ pβ).2.2 _ p, eT]
end w228282.w580425

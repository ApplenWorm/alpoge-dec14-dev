import P.M64687
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.G
open Matrix Complex w810138 Filter Topology
open w810138.w468798 (w154094 w919917)
open w810138.w527224 (w488775 w385141 w889322 w416691 w411305 w678029 w869456 w387423 w419497 v481252 w046834 v968609)
open w810138.w527224.G hiding v482476 v537254
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {G : ℕ}
theorem v817523 (A : v460876 G ℚ) : ∃ (d : ℚ) (B : v460876 G ℤ), d ≠ 0 ∧ v886128 B = d • A := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : w613553 G × w613553 G => A p.1 p.2
  choose z hz using hb
  refine ⟨(b : ℤ), of fun i j => z (i, j), Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b), ?_⟩
  ext i j
  simpa [v886128] using hz (i, j)
theorem w409909 (A : v460876 G ℤ) : (v886128 A).trace = (A.trace : ℤ) := by simp [v886128, trace]
theorem w660840 (A B : v460876 G ℤ) : v886128 (A - B) = v886128 A - v886128 B := by ext; simp [v886128]
theorem w962049 (w166225 : w556393) {𝔥 w643958 : Lie G} {z : w662671 G ℤ} {A : v460876 G ℚ} (hA : A ∈ 𝔥)
    (h : v987712 (z.map (Int.cast : ℤ → ℚ)) A ∉ w643958) : ∃ φ : w662671 G ℤ →+ ℤ, φ z ≠ 0 ∧ ∀ (L : ℕ) y,
      (∀ A, v886128 A ∈ 𝔥 → ∃ B, v886128 B ∈ w643958 ∧ w217070 L (v987712 y A) B) → (L : ℤ) ∣ φ y := by
  obtain ⟨T, hT⟩ := ((w166225 G).1 w643958.toSubmodule).2
  have h' := _root_.mt (hT _).2 h
  push Not at h'
  obtain ⟨C, c1, c2⟩ := h'
  obtain ⟨d, A', d0, e⟩ := v817523 A
  obtain ⟨d', C', d1, e'⟩ := v817523 C
  refine ⟨AddMonoidHom.mk' (fun y => (C' * v987712 y A').trace) fun _ _ => by rw [w311449, mul_add, trace_add],
    fun k => c2 ?_, fun L y k => ?_⟩
  · have w475049 : v987712 (z.map (Int.cast : ℤ → ℚ)) (d • A) = d • v987712 (z.map (Int.cast : ℤ → ℚ)) A :=
      congrArg w527224.G.v482476 (Matrix.mulVec_smul _ d (w427383 A))
    have := w409909 (C' * v987712 z A')
    rw [show (C' * v987712 z A').trace = 0 from k, w527224.G.w231131, e',
      show v886128 (v987712 z A') = v987712 (z.map (Int.cast : ℤ → ℚ)) (v886128 A') from w169061 (Int.castRingHom ℚ) z A', e, w475049] at this
    simpa [d0, d1] using this
  · obtain ⟨B, w747348, w583709⟩ := k A' (e ▸ 𝔥.smul_mem d hA)
    have := w409909 (C' * B)
    rw [w527224.G.w231131, e', smul_mul_assoc, trace_smul, (hT _).1 w747348 C c1, smul_zero] at this
    have z0 : (C' * B).trace = 0 := by exact_mod_cast this.symm
    change _ ∣ (C' * v987712 y A').trace
    rw [← sub_zero (trace _), ← z0, ← trace_sub, ← mul_sub]
    exact Finset.dvd_sum fun i _ => w899084 C' w583709 i i
theorem w350154 {u : w467740 G} {𝔥 w643958 : Lie G} (h : ∀ A ∈ 𝔥, w919917 ℚ u A ∈ w643958) (e : Module.finrank ℚ 𝔥 = Module.finrank ℚ w643958) :
    w810138.w773707 (v886128 u.1) 𝔥 w643958 := by
  let f : v460876 G ℚ →ₗ[ℚ] v460876 G ℚ := ⟨⟨w919917 ℚ u, w998033 u⟩, w080670 u⟩
  have hf : Function.Injective f := Function.LeftInverse.injective (w195912 u)
  have : 𝔥.toSubmodule.map f = w643958.toSubmodule := Submodule.eq_of_le_of_finrank_eq
    (by rintro _ ⟨A, hA, rfl⟩; exact h A hA) ((Submodule.equivMapOfInjective f hf _).finrank_eq.symm.trans e)
  refine w237743 fun A => ⟨h A, fun k => ?_⟩
  obtain ⟨B, hB, k⟩ : f A ∈ 𝔥.toSubmodule.map f := this ▸ k
  exact hf k ▸ hB
theorem w053511 {l : ℕ} {x : v460876 G ℤ} (h : w385141 l x) : w385141 l (w411305 x) := fun p q =>
  ((h p.1 q.1).mul_right _).sub ((h q.2 p.2).mul_left _)
theorem w358140 {l : ℕ} {γ δ : w467740 G} (h : w217070 l γ.1 δ.1) : w385141 l (w416691 γ - w416691 δ) := fun p q => by
  have k : w385141 l ((γ⁻¹).1 - (δ⁻¹).1) := by
    convert w923038 (w307545 (w899084 (γ⁻¹).1 h) (δ⁻¹).1) using 1
    linear_combination (norm := noncomm_ring) w596642 γ * (δ⁻¹).1 - (γ⁻¹).1 * w729119 δ
  convert ((h p.1 q.1).mul_right ((γ⁻¹).1 q.2 p.2)).add ((k q.2 p.2).mul_left (δ.1 p.1 q.1)) using 1
  simp only [w416691, Matrix.sub_apply, kroneckerMap_apply, transpose_apply]
  ring
theorem w974903 {B : ℝ} {γ : w467740 G} (h : w488775 B γ.1) : w488775 B (γ⁻¹).1 := by
  have : w154094 ℝ γ⁻¹ = -(J (Fin G) ℝ * (w154094 ℝ γ)ᵀ * J (Fin G) ℝ) := by
    linear_combination (norm := noncomm_ring) J_squared (Fin G) ℝ * w154094 ℝ γ⁻¹ + J (Fin G) ℝ * w435973 (R := ℝ) γ * w154094 ℝ γ⁻¹
      - J (Fin G) ℝ * (w154094 ℝ γ)ᵀ * J (Fin G) ℝ * w886952 (R := ℝ) γ
  exact w001993.1 (show w488775 B (w154094 ℝ γ⁻¹) from this ▸ w418729 (w924198 (w997412 (w292773 (w001993.2 h)))))
theorem w212980 {γ : w467740 G} (α : w467740 G) (h : w217070 4 γ.1 1) : w217070 4 (α * γ * α⁻¹).1 1 := by
  have := w307545 (w899084 α.1 h) (α⁻¹).1
  rwa [mul_sub, sub_mul, mul_one, w729119] at this
def w133511 {Γ : Type} [Group Γ] (K c w219439 : ℕ) (y : Γ → w662671 G ℤ) : Prop := ∀ l : ℕ, l.Prime → ¬ l ∣ w219439 →
  ∀ φ : w662671 G ℤ →+ ℤ, (∃ γ, φ (y γ) ≠ 0) → ∃ j : ℕ, w046834 K c fun γ => ∃ γ', ∃ s : ℤ, w385141 l (y γ - s • y γ') ∧
    (l : ℤ) ^ (j + 1) ∣ φ (y γ')
theorem w312980 (w395834 : w527224.w864606) (gp : w297924) (G : ℕ) : ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (σ σ' : Γ →* w467740 G) (α α' : w467740 G) (A : Set Γ)
    (y : w662671 G ℤ) (K : ℕ) (B : ℝ), Submonoid.closure A = ⊤ → (∀ γ, w217070 4 (σ γ).1 1) → (∀ γ, w217070 4 (σ' γ).1 1) → 2 ≤ B →
    w488775 B (w416691 α * y * w416691 α'⁻¹) → w527224.w681938 (w419497 α σ) A B → w527224.w681938 (w419497 α' σ') A B → ∃ w219439 : ℕ, 0 < w219439 ∧
      (w219439 : ℝ) ≤ B ^ (K + 2) ^ c ∧ w133511 K c w219439 fun γ => w416691 (σ γ) * y * w416691 (σ' γ)⁻¹ := by
  obtain ⟨c₃, w395834⟩ := w395834 G
  obtain ⟨c₄, gp⟩ := gp ((w613553 G × w613553 G) × (w613553 G × w613553 G))
  refine ⟨c₃ + 1 + c₄, fun Γ _ σ σ' α α' A y K B gen f f' hB hy s s' => ?_⟩
  obtain ⟨b, -⟩ := w395834 Γ _ _ A _ _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  let e : w662671 G ℤ →+ ((w613553 G × w613553 G) × (w613553 G × w613553 G) → ℤ) := AddMonoidHom.mk' (fun y q => y q.1 q.2) fun _ _ => rfl
  let e' : ((w613553 G × w613553 G) × (w613553 G × w613553 G) → ℤ) →+ w662671 G ℤ :=
    AddMonoidHom.mk' (fun y => of fun a b => y (a, b)) fun _ _ => rfl
  have z : ∀ γ, w416691 (w419497 α σ γ) * (w416691 α * y * w416691 α'⁻¹) * w416691 (w419497 α' σ' γ)⁻¹ =
      w416691 α * (w416691 (σ γ) * y * w416691 (σ' γ)⁻¹) * w416691 α'⁻¹ := fun γ => by
    rw [w478986, w478986, _root_.conj_inv, w027128, w027128, w027128, w027128]
    linear_combination (norm := noncomm_ring) w416691 α * w416691 (σ γ) * w107333 α * y * w416691 α'⁻¹ * w416691 α' * w416691 (σ' γ)⁻¹ * w416691 α'⁻¹
      + w416691 α * w416691 (σ γ) * y * w107333 α' * w416691 (σ' γ)⁻¹ * w416691 α'⁻¹
  obtain ⟨w219439, n1, w570428, w074350⟩ := gp Γ (fun γ => e (w416691 (w419497 α σ γ) * (w416691 α * y * w416691 α'⁻¹) * w416691 (w419497 α' σ' γ)⁻¹)) A K
    (B ^ (c₃ + 1)) gen (fun γ => by
      obtain ⟨M, h⟩ := w326220 (w419497 α σ) (w419497 α' σ') (fun γ => w212980 α (f γ)) (fun γ => w212980 α' (f' γ))
        (w416691 α * y * w416691 α'⁻¹) γ
      exact ⟨e.comp (M.comp e'), fun δ => congrArg e (h δ)⟩) (hB.trans (w962675 hB _)) fun k γ hw i =>
      ((b k γ hw).1 i.1 i.2).trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  have w399631 : ∀ x, w416691 α⁻¹ * (w416691 α * x * w416691 α'⁻¹) * w416691 α' = x := fun x => by
    linear_combination (norm := noncomm_ring) w107333 α * x * w416691 α'⁻¹ * w416691 α' + x * w107333 α'
  refine ⟨w219439, n1, w570428.trans ?_, fun l hl hd φ ⟨γ, h⟩ => ?_⟩
  · rw [← pow_mul, pow_add (K + 2)]
    exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le)
  · simp only [z] at w074350
    have := w074350 l hl hd (φ.comp (((AddMonoidHom.mulRight (w416691 α')).comp (AddMonoidHom.mulLeft (w416691 α⁻¹))).comp e'))
    obtain ⟨j, k⟩ := this.resolve_left fun k => h ((congrArg φ (w399631 _)).symm.trans (k γ))
    refine ⟨j, w785669 (fun γ ⟨γ', s, w456038, w475049⟩ => ⟨γ', s, fun i => ?_, w475049.trans (congrArg φ (w399631 _)).symm.dvd⟩) (by omega) k⟩
    have := w307545 (w899084 (w416691 α) w456038) (w416691 α'⁻¹) i.1 i.2
    rwa [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at this
theorem w003850 {Γ : Type} [Group Γ] {n K c : ℕ} {W : ℝ} (hW : 1 ≤ W) (P : Fin n → Prop) (y : Fin n → Γ → w662671 G ℤ)
    (h : ∀ i, P i → ∃ w219439 : ℕ, 0 < w219439 ∧ (w219439 : ℝ) ≤ W ∧ w133511 K c w219439 (y i)) : ∃ w219439 : ℕ, 0 < w219439 ∧ (w219439 : ℝ) ≤ W ^ n ∧
      ∀ (H : ℕ → w662671 G ℤ → Prop), (∀ i, P i → ∃ φ : w662671 G ℤ →+ ℤ, (∃ γ, φ (y i γ) ≠ 0) ∧ ∀ L z, H L z → (L : ℤ) ∣ φ z) →
        ∀ l : ℕ, l.Prime → ¬ l ∣ w219439 → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ i, P i →
          w046834 K c fun γ => ∃ γ', ∃ s : ℤ, w385141 l (y i γ - s • y i γ') ∧ H (l ^ n₀) (y i γ') := by
  have h' : ∀ i, ∃ w219439 : ℕ, 0 < w219439 ∧ (w219439 : ℝ) ≤ W ∧ (P i → w133511 K c w219439 (y i)) := fun i => by
    by_cases k : P i
    · exact (h i k).imp fun _ a => ⟨a.1, a.2.1, fun _ => a.2.2⟩
    · exact ⟨1, one_pos, by simpa using hW, fun a => (k a).elim⟩
  choose w219439 a b d using h'
  refine ⟨∏ i, w219439 i, Finset.prod_pos fun i _ => a i, ?_, fun H k l hl hd => ?_⟩
  · rw [Nat.cast_prod]
    calc _ ≤ ∏ _i : Fin n, W := by gcongr with i; exact b i
      _ = _ := by simp
  · choose! φ w456038 w475049 using k
    choose! j hj using fun i p => d i p l hl (fun x => hd (x.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))) _ (w456038 i p)
    refine ⟨Finset.univ.sup j + 1, by omega, fun i p => w785669 (fun γ ⟨γ', s, x, z⟩ => ⟨γ', s, x, ?_⟩) le_rfl (hj i p)⟩
    have := w475049 i p _ _ z
    rw [Nat.cast_pow] at this
    exact (pow_dvd_pow _ (Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ i)))).trans this
end
theorem w778835 {E : ℝ} (h : 2 ≤ E) : E * E ≤ E ^ 3 ∧ 2 * (E + 1) ≤ E ^ 3 := by
  have h1 : 2 * E ≤ E * E := by nlinarith
  have h2 : 2 * (E * E) ≤ E ^ 3 := by nlinarith
  exact ⟨by linarith, by linarith⟩
theorem w406090 {M : ℕ} {γ : w467740 (g + r)} (h : γ ∈ w457624 g r M) : w419489 γ := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx.1
  | one => exact w893815
  | mul x y _ _ a b => exact w698765 a b
  | inv x _ a => exact w208700 a

theorem w811950 (F : w196953) (w166225 : w556393) : w317388 := fun _ w395834 _ _ gp e1 e2 w504903 g r M c₀ d _ => by
  obtain ⟨c₁, w504903⟩ := w504903 g r c₀ d
  obtain ⟨c₂, w312980⟩ := w312980 w395834 gp (g + r)
  obtain ⟨c₃, e2⟩ := e2 g r
  obtain ⟨c₄, pb⟩ := w021302 3 (c₁ + c₂ + 1)
  refine ⟨c₁ + c₂ + (c₁ + 2) * c₃ + c₄, fun X hX => ?_⟩
  obtain ⟨B, e1⟩ := e1 g r M (2 ^ X ^ c₁)
  refine ⟨B, fun e _ h S Γ ρ hd w321856 => ?_⟩
  obtain ⟨s, y, n, β, w443008, T, π, A, α, w153357, D, gen, w747348, w583709, a, ha, s1, s2, ad⟩ := w504903 X e h S Γ ρ hX hd w321856
  refine ⟨s, y, n, β, w443008, T, w153357, fun K κ t => ?_⟩
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hE : (2 : ℝ) ≤ 2 ^ X ^ c₁ := le_self_pow₀ (by norm_num) (by positivity)
  have w303042 : (2 : ℝ) ^ X ^ c₁ ≤ (2 ^ X ^ c₁) ^ 3 := w962675 hE 2
  have w816711 : ∀ j γ, w217070 4 (ρ j γ).1 1 := fun j γ p q => by
    have := (w321856.grp γ).2.1 (w070244 j p) (w070244 j q)
    rw [(w321856.grp γ).1, ← w493842] at this
    change _ ∣ (w582664 j j (v388347 fun j => (ρ j γ).1) - w582664 j j (v388347 fun _ => 1) : v460876 (g + r) ℤ) p q at this
    rwa [w071019, w071019, if_pos rfl, if_pos rfl] at this
  have sh : ∀ j, w527224.w681938 (w419497 (α j) (ρ j)) A ((2 ^ X ^ c₁) ^ 3) := fun j γ k =>
    ⟨w006661 ((w747348 j).2 γ (.inl k)).1 w303042, w006661 (w974903 ((w747348 j).2 γ (.inl k)).1) w303042⟩
  have hW : (1 : ℝ) ≤ ((2 ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂ := one_le_pow₀ (by linarith)
  have w375114 : ((((2 : ℝ) ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂) ^ n ≤ Real.exp ((X + K) ^ (c₁ + c₂ + (c₁ + 2) * c₃ + c₄)) := by
    have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have := w153357.card
    simp only [← pow_mul]
    refine (pow_le_pow_left₀ (by norm_num) (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) _).trans ?_
    rw [← Real.exp_nat_mul, mul_one]
    refine Real.exp_le_exp.2 (le_trans ?_ ((pb _ (by linarith)).trans
      (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c₄ _))))
    push_cast
    calc _ ≤ ((X : ℝ) + K) ^ c₁ * 3 * (X + K) ^ c₂ * (X + K) := by
          have h1 : (X : ℝ) ≤ X + K := by linarith
          have h2 : (K : ℝ) + 2 ≤ X + K := by linarith
          have h3 : (n : ℝ) ≤ X + K := by linarith
          gcongr
      _ = _ := by ring
  have hα := fun j => (w747348 j).1
  rcases t with t | t
  · obtain ⟨w219439, n1, w570428, w074350⟩ := w003850 hW (fun i => w931005 ρ (fun u => (β i u).1) (κ i) (T i) (.inl t : w642718 g r M)) _
      fun i ⟨st, b, l1, w079641⟩ => w312980 Γ (ρ true) (ρ false) (α true) (α false) A (w416691 (κ i)) K _ gen (w816711 _) (w816711 _)
        (hE.trans w303042) (by
          have := w583709 i _ b (w406090 st.1) l1 w079641
          rw [← w027128, ← w027128]
          exact w006661 (w677139 this (w292773 (w974903 this))) (w778835 hE).1) (sh _) (sh _)
    refine ⟨w219439, n1, w570428.trans w375114, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    refine (w074350 (fun L z => ∀ A, v886128 A ∈ w902915 𝔲 (w210497 false p.2.1) → ∃ B, v886128 B ∈ w902915 𝔲 (w210497 true p.2.1) ∧ w217070 L (v987712 z A) B)
      (fun i ⟨st, b, l1, w079641⟩ => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i w059037 => w785669
        (fun γ ⟨γ', ⟨s, _, s1, s2⟩, hh⟩ => ⟨γ', 1, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i w059037)⟩
    · by_contra ne
      have w391106 : ∀ γ, w810138.w773707 (v886128 (ρ true γ * κ i * (ρ false γ)⁻¹).1) (w902915 𝔲 (w210497 false p.2.1)) (w902915 𝔲 (w210497 true p.2.1)) :=
        fun γ => w350154 (fun A hA => by_contra fun k => ne ((w962049 w166225 hA (by rwa [w174126])).imp fun φ k =>
          ⟨⟨γ, by rw [← w027128, ← w027128]; exact k.1⟩, k.2⟩)) rk
      obtain ⟨π', D'⟩ := F.w267680 D hα
      obtain ⟨δ, d1, -, -, w485701⟩ := F.w263080 hα
      have hκ := w406090 st.1
      have m := D.mem _ ⟨p, hp, rfl⟩
      have c := F.w980762 (𝔲 := ⊥) (F.w750750 (D.mem a ha)).1 d1
      rw [w485701 a (D.mem a ha)] at c
      have cl : (fun j => cond j (v089970 (κ i).1 b) b) ∈ closure (w844389 S) :=
        mem_closure_of_tendsto (f := fun x : ℝ => fun j => w210497 j (β i (x * I)).1) (b := atTop)
          (tendsto_pi_nhds.2 (by rintro (_ | _); exacts [l1.2, w079641.2]))
          ((eventually_gt_atTop 0).mono fun x hx => ⟨_, (w153357.w059037 i).2 _ (by simpa [w468798.v017302] using hx), rfl⟩)
      have := e1 Γ _ π' _ 𝔲 (v089970 (α false).1 b) (α true * κ i * (α false)⁻¹) (X ^ c₁) t D' u
        (w698765 (w698765 (hα _) hκ) (w208700 (hα _))) (by exact_mod_cast w583709 i _ b hκ l1 w079641) (F.w280848 l1.1 (hα _)).1
        (by
          convert F.w017993 hα D.mem (by rintro (_ | _); exacts [l1.1, w079641.1]) cl using 1
          funext j; cases j
          · rfl
          · change v089970 _ (v089970 _ _) = v089970 _ (v089970 _ _)
            rw [← F.w402439 l1.1 (w698765 (w698765 (hα _) hκ) (w208700 (hα _))) (hα _), inv_mul_cancel_right,
              F.w402439 l1.1 (hα _) hκ]) _ ⟨a, ha, rfl⟩ ((F.v159054 d1 c).1 _ s1) s2
        (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (w228282.w668408 _) (w485701 P (D.mem P hP))).mp (((F.v159054 d1 c).2 _).2 (ad P hP))) _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        (fun γ => by
          refine w343873 (w283938 (w283938 (F.w980762 (m true) (hα true)) (w391106 γ)) (w261230 (F.w980762 (m false) (hα false)))) ?_
          simp only [w478986]; group) α hα
        (by rw [show (α true)⁻¹ * (α true * κ i * (α false)⁻¹) * α false = κ i by group]; exact st.1)
      simp only [v481252, F.w226997 (m _) (hα _)] at this
      obtain ⟨⟨𝔮, N, w087246, w105579⟩, w358612⟩ := this
      exact no ⟨⟨𝔮, N, w087246.trans (by rw [Nat.cast_pow]; exact pow_le_pow_right₀ (by linarith) (by omega)), w105579⟩, w358612⟩
    · rw [s1 rfl, one_smul] at s2
      simp only [one_smul, ← w027128]
      exact w358140 s2
    · have := w307545 k.2 ((ρ true γ' * κ i * (ρ false γ')⁻¹)⁻¹).1
      simp only [w691979] at this
      rw [sub_mul, mul_assoc B, w729119, mul_one] at this
      simp only [← w027128, w923733]
      exact this
  · obtain ⟨w219439, n1, w570428, w074350⟩ := w003850 hW (fun i => w931005 ρ (fun u => (β i u).1) (κ i) (T i) (.inr t : w642718 g r M)) _
      fun i _ => w312980 Γ (ρ true) (ρ true) (α true) (α true) A (w411305 ((ρ true (T i)).1 - 1)) K _ gen (w816711 _) (w816711 _)
        (hE.trans w303042) (by
          rw [w272353, mul_sub, sub_mul, mul_one, w729119]
          exact w006661 (w874914 (w083196 ((w747348 true).2 _ (.inr ⟨i, rfl⟩)).1 w136660)) (w778835 hE).2) (sh _) (sh _)
    refine ⟨w219439, n1, w570428.trans w375114, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    simp only [w696869] at w074350
    refine (w074350 (fun L z => ∀ A, v886128 A ∈ w902915 (w941953 r) (w210497 true p.2.1) → ∃ B, v886128 B ∈ w902915 (w941953 r) (w210497 true p.2.1) ∧
      w217070 L (v987712 z A) B) (fun i w059037 => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i w059037 => w785669
        (fun γ ⟨γ', ⟨s, _, _, s2⟩, hh⟩ => ⟨γ', s, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i w059037)⟩
    · by_contra ne
      obtain ⟨γ, N, w087246, w105579, w358612⟩ := e2 Γ ρ π _ (T i) _ D (w153357.w317477 i true).1 (w153357.w317477 i true).2 w059037 a ha s1 ad _ ⟨p, hp, rfl⟩
        fun γ => w960584.2 fun A hA => by_contra fun k => ne ((w962049 w166225 (z := w411305 ((ρ true (γ * T i * γ⁻¹)).1 - 1)) hA (by
          rwa [show Matrix.map _ (Int.cast : ℤ → ℚ) = _ from w248230 (Int.castRingHom ℚ) _, w868788])).imp
            fun φ k => ⟨⟨γ, k.1⟩, k.2⟩)
      refine no ⟨γ, N, w087246, w105579.trans (le_trans ?_ (pow_le_pow_right₀ (by linarith)
        (show (c₁ + 2) * c₃ ≤ _ by omega))), w358612⟩
      have h5 : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
      have w911673 : (4 : ℝ) ≤ X ^ 2 := by nlinarith
      rw [pow_mul, pow_add, Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    · rw [← w049285, ← w670152]; exact w053511 s2
    · rw [w868788]; exact k.2

end w228282.w642562.G

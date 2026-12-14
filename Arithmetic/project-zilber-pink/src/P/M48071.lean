import P.M51011
import P.M91952

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w753068
open Matrix NumberField Finset
open Module (finrank)
open L (w954675 w178655 w804354 w108612 w846479)
open E (w870640)
open w926680 (w871141)

theorem w015971 {E F : w870640} {σ τ : ℂ ≃+* ℂ} (a : w822690 E σ τ) (b : w822690 F σ τ) : w822690 (E ⊔ F) σ τ := fun _ m =>
  sup_le (c := (RingHom.eqLocusField σ.toRingHom τ.toRingHom).toIntermediateField fun q => by
    show σ (algebraMap ℚ ℂ q) = τ (algebraMap ℚ ℂ q); simp) a b m
theorem v905798 (F : w870640) [FiniteDimensional ℚ F] (φ : F →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ y : F, σ y = φ y :=
  (w810138.F.w094303 F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ
theorem w361913 (E F : w870640) [NumberField E] [NumberField ↥(E ⊔ F)] {c : ℕ} (hE : finrank ℚ E ≤ c) (hF : 20 * c ^ 6 ≤ finrank ℚ F)
    (s : Finset (ℂ ≃+* ℂ)) (hs : s.card ≤ c) (f : ℂ → ℝ) (w085608 : ∀ z, 0 ≤ f z) (ξ : ↥(E ⊔ F)) {A ρ : ℝ} (A1 : 1 ≤ A) (w873201 : 0 ≤ ρ)
    (w755656 : ρ ^ c ^ 3 ≤ A⁻¹) (h : ∀ σ : ℂ ≃+* ℂ, f (σ ξ) ≤ A ^ 8 ∧ ((¬ ∃ τ ∈ s, w822690 F σ τ) → f (σ ξ) ≤ 1 ∧
      (w822690 E σ (.refl ℂ) → f (σ ξ) ≤ ρ))) : ∏ φ : ↥(E ⊔ F) →+* ℂ, f (φ ξ) ≤ A⁻¹ := by
  classical
  choose e he using v905798 (E ⊔ F)
  choose u hu using v905798 E
  let res := fun φ : ↥(E ⊔ F) →+* ℂ => φ.comp (IntermediateField.inclusion (le_sup_left : E ≤ E ⊔ F)).toRingHom
  have re : ∀ φ z (m : z ∈ E), e φ z = res φ ⟨z, m⟩ := fun φ z m => he φ ⟨z, le_sup_left (a := E) m⟩
  obtain ⟨w757149, hb⟩ : ∃ t : Finset _, ∀ φ, φ ∈ t ↔ ∃ τ ∈ s, w822690 F (e φ) τ := ⟨univ.filter _, fun _ => mem_filter_univ _⟩
  obtain ⟨fix, hx⟩ : ∃ t : Finset _, ∀ φ, φ ∈ t ↔ w822690 E (e φ) (.refl ℂ) := ⟨univ.filter _, fun _ => mem_filter_univ _⟩
  have w879939 : (univ : Finset (E →+* ℂ)).card ≤ c := (Embeddings.card E ℂ).trans_le hE
  have c1 : 1 ≤ c := Module.finrank_pos.trans_le hE
  have h1 : w757149.card ≤ c * c := by
    refine (card_le_card (t := s.biUnion fun τ => univ.filter fun φ => w822690 F (e φ) τ) fun φ m => by simpa using (hb φ).1 m).trans
      ((card_biUnion_le_card_mul _ _ c fun τ _ => (card_le_card_of_injOn res (fun _ _ => mem_univ _) fun φ a ψ b w =>
        RingHom.ext fun z => ?_).trans w879939).trans (by gcongr))
    rw [← he, ← he]
    exact w015971 (fun z m => by rw [re φ z m, re ψ z m, w])
      (fun z m => ((mem_filter.1 a).2 z m).trans ((mem_filter.1 b).2 z m).symm) z z.2
  have h2 : 20 * c ^ 6 ≤ c * fix.card := by
    refine hF.trans ((IntermediateField.finrank_le_of_le_right (le_sup_right : F ≤ E ⊔ F)).trans ((Embeddings.card _ ℂ).ge.trans
      ((card_le_card_of_injOn (t := univ ×ˢ fix) (fun φ => (res φ, (u (res φ)).symm.toRingHom.comp φ)) (fun φ _ => ?_)
        fun φ _ ψ _ w => ?_).trans (by rw [card_product]; gcongr))))
    · exact mem_product.2 ⟨mem_univ _, (hx _).2 fun z m => (re _ z m).trans
        ((u (res φ)).symm_apply_eq.2 (hu (res φ) ⟨z, m⟩).symm)⟩
    · obtain ⟨a, b⟩ := Prod.mk.inj w
      rw [a] at b
      exact RingHom.ext fun z => (u (res ψ)).symm.injective (RingHom.congr_fun b z)
  have h3 : c ^ 3 * (8 * w757149.card + 1) ≤ (fix \ w757149).card := by
    have := le_card_sdiff w757149 fix
    have : 20 * c ^ 5 ≤ fix.card := Nat.le_of_mul_le_mul_left (le_of_eq_of_le (by ring) h2) c1
    have : c ^ 3 * (8 * w757149.card + 1) ≤ 8 * c ^ 5 + c ^ 3 := le_of_le_of_eq (b := c ^ 3 * (8 * (c * c) + 1)) (by gcongr) (by ring)
    have : c ^ 3 ≤ c ^ 5 := pow_le_pow_right₀ c1 (by norm_num)
    have : c * c ≤ c ^ 5 := (pow_two c).ge.trans (pow_le_pow_right₀ c1 (by norm_num))
    omega
  have w288486 : ρ ≤ 1 := (pow_le_one_iff_of_nonneg w873201 (by positivity)).1 (w755656.trans (inv_le_one_of_one_le₀ A1))
  calc _ ≤ ∏ φ, (if φ ∈ w757149 then A ^ 8 else 1) * (if φ ∈ fix \ w757149 then ρ else 1) := prod_le_prod₀ (fun _ _ => w085608 _) fun φ _ => by
        obtain ⟨a, b⟩ := h (e φ)
        rw [he] at a b
        rw [← hb, ← hx] at b
        by_cases w : φ ∈ w757149
        · simpa [w] using a
        · by_cases w' : φ ∈ fix
          exacts [by simpa [w, w'] using (b w).2 w', by simpa [w, w'] using (b w).1]
    _ = (A ^ 8) ^ w757149.card * ρ ^ (fix \ w757149).card := by simp only [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const]
    _ ≤ (A ^ 8) ^ w757149.card * A⁻¹ ^ (8 * w757149.card + 1) := mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one w873201 w288486 h3).trans
        ((pow_mul _ _ _).trans_le (pow_le_pow_left₀ (by positivity) w755656 _))) (by positivity)
    _ = A⁻¹ := by rw [pow_succ A⁻¹, ← pow_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, one_mul]

section
variable {n m : ℕ} {L : w148367 n} {L₁ : w148367 m} {ι κ μ : Type} {F : w870640}
theorem w455847 (x : w295602 n ℝ) : w178655 L (v337716 x) = (w178655 L x).map (↑) := by
  show _ = Complex.ofRealHom.mapMatrix _
  rw [w178655, w178655, two_smul, two_smul, w108612]
  simp only [map_add, map_one, map_pow]; rfl
theorem w881442 {J : Matrix (Fin m) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin m) ℂ} {ε π : w427199 n ℂ} (p : w275744 L L₁ J J' ε) (w144364 : Jᴴ = Jᵀ)
    (w367494 : J'ᴴ = J'ᵀ) {x : w295602 n ℂ} {x₁ : w295602 m ℂ} (e : J' *ᵥ x₁ = ε *ᵥ x) (i : π * ε * π = π * ε ∨ π * ε * π = ε * π)
    (k : πᴴ * w825663 L ℂ = w825663 L ℂ * π) (t : w178655 L x * π = π ∨ w178655 L x * π = -π) (a : w427199 m ℂ) (h : a = J * π * J') :
    a * a = a ∧ aᴴ * w825663 L₁ ℂ = w825663 L₁ ℂ * a ∧ (w178655 L₁ x₁ * a = a ∨ w178655 L₁ x₁ * a = -a) := by
  subst h
  have u : ad L₁ ℂ x₁ * J = J * ad L ℂ x := by rw [← p.w039569, e, w061318 p.e, ← Matrix.mul_assoc, p.b]
  have w : w178655 L₁ x₁ * (J * π * J') = J * (w178655 L x * π) * J' := by
    simp only [w178655, pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← u]
    simp only [Matrix.mul_assoc, ← u]
  have k' := congrArg transpose p.w825663
  simp only [transpose_mul, transpose_transpose, w804354] at k'
  refine ⟨?_, ?_, t.imp (fun t => by rw [w, t]) fun t => by rw [w, t, Matrix.mul_neg, Matrix.neg_mul]⟩
  · rw [show J * π * J' * (J * π * J') = J * (π * (J' * J) * π) * J' by simp only [Matrix.mul_assoc], p.a]
    obtain i | i := i <;> rw [i]
    exacts [by simp only [Matrix.mul_assoc, p.c], by simp only [← Matrix.mul_assoc, p.b]]
  · rw [conjTranspose_mul, conjTranspose_mul, w144364, w367494, Matrix.mul_assoc, Matrix.mul_assoc, p.w825663, ← Matrix.mul_assoc _ _ J', k]
    simp only [← Matrix.mul_assoc, k']
theorem w540095 [Fintype κ] {A : Matrix ι κ ℂ} {B : Matrix κ μ ℂ} (a : w650035 F A) (b : w650035 F B) : w650035 F (A * B) :=
  fun i j => sum_mem fun k _ => mul_mem (a i k) (b k j)
theorem w513434 (A : Matrix ι κ ℚ) : w650035 F (w871141 A) := fun _ _ => SubfieldClass.ratCast_mem F _
theorem w886285 [Fintype ι] {π : ι → w427199 n ℂ} (a : ∀ i, w650035 F (π i)) : w650035 F (1 - ∑ i, π i) := fun i j =>
  sub_mem (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (by rw [Matrix.sum_apply]; exact sum_mem fun k _ => a k i j)
theorem w071849 (t : w062698 F) {A : Matrix ι κ ℂ} (a : w650035 F A) (σ : ℂ ≃+* ℂ) : (A.map σ)ᴴ = (A.map σ)ᵀ :=
  Matrix.ext fun i j => (t.2 _ (t.2 _ (a j i) σ).1 σ).2
theorem w021289 {U : w508236 n} {x : w295602 n ℝ} (a : x ∈ w398963 U) : v337716 x ∈ v015092 U :=
  L.w101330.2 fun φ => L.w990276.1 a (φ ∘ₗ Complex.ofRealHom.toAddMonoidHom.toRatLinearMap)
end

section
variable {D D' : w063846} {i : w231743 D D'} {c q c₁ C C' q₁ : ℕ} {s : w329807 i c q} {τ : w445784 s} (κ : w886229 τ c₁ C C' q₁)
def w596062 (j : Fin s.R'.m) (g : w476069 κ.D₁.n) : ℂ :=
  (s.R'.π j * κ.b.J' * w871141 g.1 * κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J' * w871141 g⁻¹.1 * κ.b.J).trace
theorem w962039 (σ : ℂ ≃+* ℂ) : κ.b.J'.map σ *ᵥ v337716 κ.x' = s.ε.map σ *ᵥ v337716 i.x' := by
  have : κ.b.J' * w622489 ℂ κ.b.ι = s.ε := by
    have := congrArg (κ.b.J' * ·) κ.b.w403562.2.2.2.1
    simpa only [← Matrix.mul_assoc, κ.b.w403562.1, κ.b.w403562.2.2.1] using this
  rw [← congrArg (·.map σ) this, w471523, ← mulVec_mulVec, w886229.x', W.w039537, L.w801708]
  congr 2
  exact Matrix.ext fun a b => by simp [w622489]
theorem v447657 (w754461 : w513712) (g : w476069 κ.D₁.n) (hg : w954675 κ.D₁.L g.1) (σ : ℂ ≃+* ℂ) (j : Fin s.R'.m) : ‖σ (w596062 κ j g)‖ ≤ v840495 κ.D₁ κ.x' g ∧
    (σ (w596062 κ j g) = 0 → κ.b.J.map σ * (s.R'.π j).map σ * κ.b.J'.map σ * w871141 g.1 *
      (κ.b.J.map σ * (1 - ∑ j, s.R'.π j) * κ.b.J'.map σ) = 0) := by
  have w022064 := s.w022064.2.1
  have jp := (w254877 κ.b s.w451517.1.fa.2.2.1).map σ
  obtain ⟨k, e⟩ := (w022064.pr j).2.2.2.2.2 σ
  have hx := w021289 w022064.pt.1.2.2
  have w219224 : ∀ k, (s.R'.π k)ᴴ * w825663 D.L ℂ = w825663 D.L ℂ * s.R'.π k := fun k => by
    rw [← w006948, ← (w022064.pr k).2.2.2.2.1]; rfl
  have T := fun π => w881442 (π := π) jp (w071849 s.fl.1 κ.b.rat.1 σ) (w071849 s.fl.1 κ.b.rat.2.1 σ) (w962039 κ σ)
  have := w754461 κ.D₁ g (κ.b.J.map σ * s.R'.π k * κ.b.J'.map σ) (κ.b.J.map σ * (1 - ∑ j, s.R'.π j) * κ.b.J'.map σ) _ κ.x'
    (κ.b.w910061.2.2.1.2.2.2.1 _ w022064.pt.1.1) hg (w455847 _) fun a m => (List.mem_pair.1 m).elim
    (T _ (.inl (w371712 s.R' k jp.e)) (w219224 k) ?_ a) (T _ (.inr (w231635 fun y => ?_)) ?_ (.inl (w231635 fun y => ?_)) a)
  · rw [w596062, trace_mul_comm, v767815]
    simpa only [w471523, w085679, w936343 σ w022064, e, Matrix.mul_assoc] using this
  · obtain ⟨β, w⟩ : ∃ β : ℂ, w178655 D.L (v337716 i.x') * s.R'.π k = β • s.R'.π k := ⟨1 + 2 * (s.R'.α k (v337716 i.x') * s.R'.α k (v337716 i.x')), by
      rw [w178655, pow_two, add_mul, one_mul, smul_mul_assoc, mul_assoc, w138806 s.R' k hx, mul_smul_comm, w138806 s.R' k hx, add_smul,
        one_smul, mul_smul, mul_smul]⟩
    have := congrArg (HMul.hMul (w178655 D.L (v337716 i.x'))) w
    rw [← mul_assoc, L.w310680 (L.w178239 (connectedComponentIn_subset _ _ w022064.pt.1.1)), one_mul, mul_smul_comm, w] at this
    have : ((β - 1) * (β + 1)) • s.R'.π k = 0 := by
      rw [show (β - 1) * (β + 1) = β * β - 1 by ring, sub_smul, mul_smul, ← this, one_smul, sub_self]
    rw [w]
    obtain z | z := smul_eq_zero.1 this
    · exact (mul_eq_zero.1 z).imp (fun z => by rw [sub_eq_zero.1 z, one_smul]) fun z => by
        rw [eq_neg_of_add_eq_zero_left z, neg_smul, one_smul]
    · exact .inl (by rw [z, smul_zero])
  · simp only [← mulVec_mulVec]
    exact w226395 s.R' (w607510 s.R' jp.e (w894294 s.R' y))
  · rw [conjTranspose_sub, conjTranspose_one, conjTranspose_sum, sub_mul, mul_sub, sum_mul, mul_sum, one_mul, mul_one]
    simp only [w219224]
  · rw [← mulVec_mulVec, w178655, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec _ (ad _ _ _),
      (s.R'.w648953 _ hx).1 _ (w894294 s.R' y), mulVec_zero, smul_zero, add_zero]
theorem w152785 (τ : w445784 s) (l : w682678) : ‖(τ.N : ℚ_[l])‖ = if l ∈ τ.𝓛 then ((l.1 : ℝ) ^ τ.a l)⁻¹ else 1 := by
  rw [w445784.N, Nat.cast_prod, norm_prod, ← prod_ite_eq' τ.𝓛 l fun l' => ((l.1 : ℝ) ^ τ.a l')⁻¹]
  refine prod_congr rfl fun l' _ => ?_
  rw [w225675 l (pow_pos l'.2.pos _), l'.2.factorization_pow, Finsupp.single_apply]
  by_cases e : l' = l
  · rw [if_pos e, if_pos (show l'.1 = l.1 from e ▸ rfl)]
  · rw [if_neg e, if_neg fun z => e (Subtype.ext z), pow_zero, inv_one]
theorem w946033 (w770129 : w374916) (τ : w445784 s) {A : w427199 D.n ℂ} (hA : w650035 i.F A) (h : ∀ j, s.R'.z j ∈ lo D.L (-τ.hw) (-1) →
    s.R'.π j * A * (1 - ∑ j, s.R'.π j) = 0) (j : Fin s.R'.m) (hj : ad D.L ℂ (s.R'.z j) * i.e ≠ 0) :
    s.R'.π j * A * (1 - ∑ j, s.R'.π j) = 0 := by
  have w022064 := s.w022064.2.1
  obtain ⟨w₁, w₂, w₃, w₄⟩ := τ.w504903.w
  have w391106 : ∀ σ, w822690 i.F σ (.refl ℂ) → ∀ j k, (s.R'.π k).map σ = s.R'.π j → s.R'.π k * A * (1 - ∑ j, s.R'.π j) = 0 →
      s.R'.π j * A * (1 - ∑ j, s.R'.π j) = 0 := fun σ a j k e z => by
    rw [← e, ← w915113 σ hA a, ← w936343 σ w022064, ← w471523, ← w471523, z]; exact Matrix.map_zero _ (map_zero σ)
  obtain ⟨σ, hσ, w⟩ : ∃ σ, w822690 i.F σ (.refl ℂ) ∧ s.R'.α j (σ ∘ τ.hw) ≠ 0 := by
    by_contra! w
    exact hj (((w770129 _ _ D.L D'.L ℂ _ s.R' _ _ _ (L.w084195 D.mem) (L.w084195 D'.mem) s.w451517.2.2.1 s.w451517.2.2.2.2.1).2.2.2 j).2.1
      fun a m => Submodule.span_le (p := LinearMap.ker (s.R'.α j)).2 (by rintro _ ⟨σ, p, rfl⟩; exact w σ p)
        (s.hy.2.2.2.2.2.2.2.1 _ w₁ w₂ w₃ (fun z m => let ⟨k, e⟩ := spec w₄ m; ⟨k, by simpa using e⟩) a m))
  obtain ⟨k, e⟩ := (w022064.pr j).2.2.2.2.2 σ.symm
  replace e : (s.R'.π k).map σ = s.R'.π j := e ▸ Matrix.ext fun a b => σ.apply_symm_apply _
  refine w391106 σ hσ j k e ?_
  obtain ⟨m, hm⟩ := w511838 s.R' k w₁ w₄
  obtain l | rfl | l := lt_trichotomy m 0
  · refine w391106 starRingAut (fun z m => (s.fl.1.2 z m (.refl ℂ)).2) k (s.R'.w571971 k) ((w022064.pr _).2.2.2.2.1.trans (by rw [w893947]))
      (h _ (w535509 (j := m) (by omega) (w719129.2 ?_)))
    rw [w846479, neg_mulVec, ((s.R'.w648953 _ w₁).2 _).1, ((s.R'.w648953 _ w₁).2 _).2, hm, neg_smul, neg_neg]
  · have := congrArg (·.map σ) (w138806 s.R' k w₁)
    simp only [w471523, w600122, e, w138806 s.R' j (w210872 σ w₁), hm, Int.cast_zero, zero_smul, Matrix.map_zero _ (map_zero σ)] at this
    exact absurd ((s.R'.w314679 j).2.1.symm.trans (by rw [(smul_eq_zero.1 this).resolve_left w, zero_mulVec])) (s.R'.w314679 j).1
  · refine h _ (w535509 (j := -m) (by omega) (w719129.2 ?_))
    rw [w846479, neg_mulVec, ((s.R'.w648953 _ w₁).2 _).1, hm, Int.cast_neg, neg_smul]
end

theorem w537118 (w075365 : w210422) (w366517 : w697220) (w754461 : w513712) (w209878 : w424224) (w770129 : w374916) : w718370 := fun c c₁ => by
  obtain ⟨C₀, h₀⟩ := w366517 c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨k, hk⟩ := h₀ C C' hC
  clear h₀
  refine ⟨(k + 11) * (c * c₁), fun D D' i q s τ q₁ κ hf q₂ H a a' ta w204830 hH hN j hj y hy => ?_⟩
  replace hk := hk D D' i q s τ q₁ κ q₂ a a' ta w204830
  have w022064 := s.w022064.2.1
  have jp := w254877 κ.b s.w451517.1.fa.2.2.1
  have := congrArg (· *ᵥ y) (w946033 w770129 τ (w540095 (w540095 κ.b.rat.2.1 (w513434 (a * a'⁻¹).1)) κ.b.rat.1) (fun j hj => ?_) j hj)
  · simpa only [← mulVec_mulVec, w226395 s.R' hy, zero_mulVec] using this
  have ar := fun σ => v447657 κ w754461 (a * a'⁻¹) (mul_mem ta.1 (inv_mem w204830.1)).1.1.1 σ j
  by_contra ne
  have x0 : w596062 κ j (a * a'⁻¹) ≠ 0 := fun z => ne (w231635 fun y => by
    have e : κ.b.J * s.R'.π j * κ.b.J' * w871141 (a * a'⁻¹).1 * (κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J') = 0 := (ar (.refl ℂ)).2 z
    have := congrArg (fun X => (s.R'.π j * κ.b.J' * X * κ.b.J) *ᵥ (1 - ∑ j, s.R'.π j) *ᵥ y) e
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ κ.b.J' κ.b.J, jp.a, w371712 s.R' j jp.e, Matrix.mul_assoc _ s.ε κ.b.J', jp.c,
      Matrix.mul_zero, Matrix.zero_mul, zero_mulVec] at this ⊢
    rwa [← mulVec_mulVec, ← mulVec_mulVec, w226395 s.R' (w607510 s.R' jp.e (w894294 s.R' y)), mulVec_mulVec, Matrix.mul_assoc, jp.b,
      mulVec_mulVec] at this)
  have q0 := κ.b.w910061.2.1
  have p0 := ta.2.1
  have := s.w022064.1.pt.2.2.1
  have := w022064.pt.2.2.1
  have := s.fl.1.1
  have : NumberField ↥(s.L ⊔ s.L') := {}
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have w372150 : ∀ j, w650035 (s.L ⊔ s.L' ⊔ i.F) (s.R'.π j) := fun j p r =>
    le_sup_left (a := s.L ⊔ s.L') (le_sup_right (a := s.L) ((w022064.pr j).2.2.1 p r))
  have w359042 : w650035 (s.L ⊔ s.L' ⊔ i.F) κ.b.J := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.1 p r)
  have w759308 : w650035 (s.L ⊔ s.L' ⊔ i.F) κ.b.J' := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 p r)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ↥(s.L ⊔ s.L' ⊔ i.F), ξ.1 = w596062 κ j (a * a'⁻¹) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := ⟨⟨_, sum_mem fun p _ =>
    w540095 (w540095 (w540095 (w540095 (w540095 (w540095 (w540095 (w372150 j) w759308) (w513434 _)) w359042) (w886285 w372150)) w759308) (w513434 _)) w359042 p p⟩ *
      q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4), by push_cast; rfl⟩
  have w105730 : ∀ σ : ℂ ≃+* ℂ, σ ξ = σ (w596062 κ j (a * a'⁻¹)) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := fun σ => by simp [hξ]
  have w590009 : 1 ≤ q₁ + q₂ + H := by omega
  have := w209878 _ ξ τ.N ((q₁ + q₂ + H : ℕ) ^ (k + 11)) (fun z => by
      have := congrArg Subtype.val z
      rw [hξ] at this
      simp [x0, q0.ne', p0.ne'] at this)
    (Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt hN)) (fun φ => ?_) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, ?_⟩
  · rw [← pow_mul] at this
    norm_cast at this
    exact hN.not_ge (this.trans (Nat.pow_le_pow_right w590009 (Nat.mul_le_mul_left _
      ((IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul s.w022064.2.2 κ.num.2.2.1)))))
  · obtain ⟨σ, e⟩ := v905798 _ φ
    have := (ar σ).1.trans hH
    simp only [← e, w105730, norm_mul, norm_pow, Complex.norm_natCast]
    calc _ ≤ ((q₁ + q₂ + H : ℕ) : ℝ) * (q₁ + q₂ + H : ℕ) ^ k * ((q₁ + q₂ + H : ℕ) ^ 6 * (q₁ + q₂ + H : ℕ) ^ 4) := by
          gcongr
          exacts [this.trans (Nat.cast_le.2 (by omega)), by omega, by omega, by omega]
      _ = _ := by ring
  obtain ⟨l, rfl⟩ : ∃ l' : w682678, l'.1 = l := ⟨⟨l, Fact.out⟩, rfl⟩
  show ∏ φ : _ →+* ℂ, (τ.v l).ν (φ ξ) ≤ _
  have n1 : ∀ N : ℕ, (τ.v l).ν N ≤ 1 := fun N => (w075365 2).2.1 _ _ (isIntegral_natCast N)
  rw [Rat.cast_natCast, w152785]
  split_ifs with hl
  · obtain ⟨S, hS, cS⟩ := s.fl.2.2.2.2.2.1 l (τ.v l)
    obtain ⟨-, -, -, w575353, -, rc, -⟩ := τ.pl l hl
    have A1 : (1 : ℝ) ≤ l.1 ^ τ.a l := one_le_pow₀ (v596482 l)
    have c1 : 0 < c := Module.finrank_pos.trans_le s.w022064.2.2
    refine w361913 _ _ s.w022064.2.2 hf S hS _ (τ.v l).ν.nonneg ξ A1 (ρ := max (τ.r l) (l.1 ^ τ.a l)⁻¹) (by positivity) ?_ fun σ => ?_
    · obtain e | e := max_choice (τ.r l) (l.1 ^ τ.a l)⁻¹ <;> rw [e]
      exacts [by rwa [← one_div, le_div_iff₀ (by positivity)],
        pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ A1) (by positivity)]
    have u : (τ.v l).ν (σ ξ) ≤ (τ.v l).ν (σ (w596062 κ j (a * a'⁻¹)) * q₁ ^ k) := by
      rw [w105730, map_mul]; exact mul_le_of_le_one_right ((τ.v l).ν.nonneg _) (by exact_mod_cast n1 (q₁ ^ 6 * q₂ ^ 4))
    obtain ⟨u₁, w188269⟩ := hk j hj l hl σ
    exact ⟨u.trans (u₁.trans_eq (pow_mul' _ _ _)), fun nb => (w188269 fun ⟨ρ, p, e⟩ => nb ((cS ρ p).imp fun _ w =>
      ⟨w.1, fun z m => (e z m).trans (w.2 z m)⟩)).imp u.trans fun w e => u.trans (w e)⟩
  · refine prod_le_one₀ (fun _ _ => (τ.v l).ν.nonneg _) fun φ _ => ?_
    obtain ⟨σ, e⟩ := v905798 _ φ
    have w603763 : ∀ N : ℕ, 0 < N → 0 < (τ.v l).ν N := fun N p => (τ.v l).ν.pos (Nat.cast_ne_zero.2 p.ne')
    have u₁ := w603763 _ q0
    have w188269 := w603763 _ p0
    have w889891 := fun j => w614080 σ w075365 (τ.v l).toVal (w022064.pr j).2.1 κ.num.1 q0
    have w521249 := w614080 σ w075365 (τ.v l).toVal κ.b.rat.2.2.1 dvd_rfl q0
    have w781913 := w614080 σ w075365 (τ.v l).toVal κ.b.rat.2.2.2.1 dvd_rfl q0
    have w277002 := w137032 ((one_le_inv₀ u₁).2 (n1 _)) w889891
    have G : ∀ a a', κ.w062698 q₂ a → κ.w062698 q₂ a' → w779333 (τ.v l).toVal (((τ.v l).ν q₂)⁻¹ * ((τ.v l).ν q₂)⁻¹) (w871141 (a * a'⁻¹).1) :=
      fun a a' p p' => by
        rw [← w106470 (τ.v l), map_mul, map_inv, w378530]
        exact w786225 _ (((p.2.2 l).1 hl).1.mul ((p'.2.2 l).1 hl).2 (by positivity) (by positivity))
    have := w225939 ((((((((w889891 j).mul w781913 (by positivity) (by positivity)).mul (G a a' ta w204830) (by positivity) (by positivity)).mul w521249
      (by positivity) (by positivity)).mul w277002 (by positivity) (by positivity)).mul w781913 (by positivity) (by positivity)).mul
      (G a' a w204830 ta) (by positivity) (by positivity)).mul w521249 (by positivity) (by positivity)) (by positivity)
    rw [← e, w105730, mul_right_comm, map_mul, map_mul, w596062, v767815, show (a * a'⁻¹)⁻¹ = a' * a⁻¹ by group]
    simp only [w471523, w085679, w547636, w387720, w496204, map_mul, map_pow]
    refine mul_le_one₀ ((mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by field_simp)) (by positivity)
      (pow_le_one₀ u₁.le (n1 _))
end w581521.w608183.w753068

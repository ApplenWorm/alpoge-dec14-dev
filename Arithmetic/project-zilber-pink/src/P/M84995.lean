import P.M28198
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w556393
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R : Type} [Field R]
theorem w001122 (a : v460876 g R) (v : w772616 g r R) (v' : Matrix (Fin r) (w613553 g) R) (S c d : w599178 r R) (x y) :
    w683382 a v v' S c d (w694113 g r x) (w694113 g r y) = fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d) x y := by
  simp only [w683382, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
def w311579 (R : Type) [CommRing R] {m n m' n' : Type} (e : m' → m) (f : n' → n) : Matrix m n R →ₗ[R] Matrix m' n' R where
  toFun A := A.submatrix e f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
abbrev w656684 (R : Type) [CommRing R] : v460876 (g + r) R →ₗ[R] v460876 g R := w311579 R (fun i => w694113 g r (.inl i)) fun i => w694113 g r (.inl i)
abbrev w835325 (R : Type) [CommRing R] : v460876 (g + r) R →ₗ[R] w772616 g r R :=
  w311579 R (fun i => w694113 g r (.inl i)) fun j => w694113 g r (.inr (.inr j))
abbrev w785456 (R : Type) [CommRing R] : v460876 (g + r) R →ₗ[R] w599178 r R :=
  w311579 R (fun i => w694113 g r (.inr (.inl i))) fun j => w694113 g r (.inr (.inr j))
variable (c c' : R) (a a' : v460876 g R) (v v' : w772616 g r R) (S S' : w599178 r R)
theorem w590076 : w656684 R (v602622 c a v S) = a := Matrix.ext fun _ _ => w001122 ..
theorem w866828 : w835325 R (v602622 c a v S) = v := Matrix.ext fun _ _ => w001122 ..
theorem w397738 : w785456 R (v602622 c a v S) = S := Matrix.ext fun _ _ => w001122 ..
theorem w051862 (j : Fin r) : v602622 c a v S (w694113 g r (.inr (.inr j))) (w694113 g r (.inr (.inr j))) = c :=
  (w001122 ..).trans (by simp)
def w176804 (R : Type) [Field R] : w772616 g r R →ₗ[R] w772616 g r R →ₗ[R] w599178 r R := LinearMap.mk₂ R w601501
  (fun a b c => by simp only [w601501, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [w601501, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [w601501, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [w601501, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem w968964 : w601501 v v' = w176804 R v v' := rfl
theorem w063415 : w601501 v v' = -w601501 v' v := (neg_sub _ _).symm
theorem w419177 : w176804 R v v = 0 := sub_self _
theorem w580215 : w601501 v 0 = 0 := (w176804 R v).map_zero
theorem w932000 : w601501 0 v = 0 := by rw [w063415, w580215, neg_zero]
theorem w770359 : w238469 (0 : v460876 g R) := by simp [w238469]
variable (m1 : w819929)
include m1
theorem w108492 : v602622 c a v S = v602622 c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' :=
  ((m1 g r).1 R c c' 0 a a' v v' S S').2.1
theorem w659188 : v602622 c a v S + v602622 c' a' v' S' = v602622 (c + c') (a + a') (v + v') (S + S') := by
  simpa only [one_smul, one_mul] using ((m1 g r).1 R c c' 1 a a' v v' S S').1
theorem w979114 : v602622 c a v S - v602622 c' a' v' S' = v602622 (c - c') (a - a') (v - v') (S - S') := by
  simpa only [neg_smul, one_smul, neg_mul, one_mul, ← sub_eq_add_neg] using ((m1 g r).1 R c c' (-1) a a' v v' S S').1
theorem w315849 : v602622 (0 : R) 0 (0 : w772616 g r R) 0 = 0 := by
  simpa only [sub_self] using (w979114 (0 : R) 0 0 0 (0 : w772616 g r R) 0 0 0 m1).symm
theorem w651891 : c' • v602622 c a v S = v602622 (c' * c) (c' • a) (c' • v) (c' • S) := by
  simpa only [zero_add, w315849 m1] using ((m1 g r).1 R 0 c c' 0 a 0 v 0 S).1
theorem w573579 : (w601501 v v').IsSymm := ((m1 g r).1 R 0 0 0 0 0 v v' 0 0).2.2.2.1
variable {a a'} in
theorem w474558 (h : w238469 a) (h' : w238469 a') : ⁅v602622 c a v S, v602622 c' a' v' S'⁆ =
    v602622 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (w601501 v v' + (2 * c') • S - (2 * c) • S') :=
  ((m1 g r).1 R c c' 0 a a' v v' S S').2.2.2.2 h h'
def w906864 (R : Type) [Field R] (m1 : w819929) : (R × v460876 g R × w772616 g r R × w599178 r R) →ₗ[R] v460876 (g + r) R where
  toFun x := v602622 x.1 x.2.1 x.2.2.1 x.2.2.2
  map_add' _ _ := (w659188 _ _ _ _ _ _ _ _ m1).symm
  map_smul' _ _ := (w651891 _ _ _ _ _ m1).symm
end

section
variable {G : ℕ} {α β : v460876 G ℚ} {𝔩 𝔪 𝔫 : Lie G}
theorem w355874 (h : IsUnit α.det) (A B : v460876 G ℚ) : α * ⁅A, B⁆ * α⁻¹ = ⁅α * A * α⁻¹, α * B * α⁻¹⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ h]
theorem w938256 (h : IsUnit α.det) (A : v460876 G ℚ) : α * (α⁻¹ * A * α) * α⁻¹ = A := by
  rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ h, mul_nonsing_inv_cancel_left _ _ h]
def w659328 (α : v460876 G ℚ) : v460876 G ℚ →ₗ[ℚ] v460876 G ℚ := LinearMap.mulRight ℚ α⁻¹ ∘ₗ LinearMap.mulLeft ℚ α
theorem w648601 (h : IsUnit α.det) (𝔪 : Lie G) : ∃ 𝔩, w773707 α 𝔩 𝔪 :=
  ⟨⟨𝔪.toSubmodule.comap (w659328 α), fun {x y} hx hy => 
    Set.mem_of_eq_of_mem (s := (𝔪 : Set _)) (w355874 h x y) (𝔪.lie_mem hx hy)⟩,
    fun _ => Iff.rfl⟩
theorem w066414 (h : IsUnit α.det) (c : w773707 α 𝔩 𝔪) : w773707 α⁻¹ 𝔪 𝔩 := fun A => by
  rw [c, nonsing_inv_nonsing_inv _ h, w938256 h]
theorem w922011 (h : IsUnit α.det) (𝔩 : Lie G) : ∃ 𝔪, w773707 α 𝔩 𝔪 :=
  (w648601 (isUnit_nonsing_inv_det _ h) 𝔩).imp fun _ c => nonsing_inv_nonsing_inv _ h ▸ w066414 (isUnit_nonsing_inv_det _ h) c
theorem w086033 (c : w773707 α 𝔩 𝔪) (c' : w773707 β 𝔪 𝔫) : w773707 (β * α) 𝔩 𝔫 := fun A => by
  rw [c, c', Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
theorem w278286 (h : IsUnit α.det) (c : w773707 α 𝔩 𝔪) : w773707 α 𝔩.normalizer 𝔪.normalizer := fun A => by
  simp only [LieSubalgebra.mem_normalizer_iff]
  refine ⟨fun hA B hB => ?_, fun hA B hB => ?_⟩
  · rw [← w938256 h B, ← w355874 h, ← c]
    exact hA _ ((c _).2 (by rwa [w938256 h]))
  · rw [c, w355874 h]
    exact hA _ ((c _).1 hB)
theorem w907795 {w431854 w123794 : Lie G} (h : IsUnit α.det) (c : w773707 α 𝔩 𝔪) (c' : w773707 α w431854 w123794) : 𝔩 ≤ w431854 ↔ 𝔪 ≤ w123794 :=
  ⟨fun hl B hB => by
    rw [← w938256 h B] at hB ⊢
    exact (c' _).1 (hl ((c _).2 hB)), fun hm A hA => (c' _).2 (hm ((c _).1 hA))⟩
theorem w973586 (γ : w467740 G) : (v886128 γ.1)⁻¹ = v886128 γ⁻¹.1 := Matrix.inv_eq_right_inv (by
  refine (w336280 ℚ _ _).symm.trans ?_
  rw [← Submonoid.coe_mul, mul_inv_cancel]
  exact Matrix.map_one _ Int.cast_zero Int.cast_one)
end
theorem w315547 {α : v460876 (g + r) ℚ} (h : v879467 α) : IsUnit α.det := SymplecticGroup.symplectic_det h.1

variable (m1 : w819929) {𝔨 𝔪 : Lie (g + r)} {c : ℚ} {a : v460876 g ℚ} {v : w772616 g r ℚ} {S : w599178 r ℚ}
include m1
theorem w294847 {A : v460876 (g + r) ℚ} : w155687 A ↔ ∃ c a v S, w238469 a ∧ S.IsSymm ∧ A = v602622 c a v S :=
  ⟨fun ⟨h, c, hc⟩ => ⟨-c, ((m1 g r).2.1 ℚ A (-c)).1 ⟨h, by rwa [neg_neg]⟩⟩,
    fun ⟨c, h⟩ => (((m1 g r).2.1 ℚ A c).2 h).imp_right fun h => ⟨_, h⟩⟩
theorem w240889 (h : w155687 (v602622 c a v S)) : w238469 a ∧ S.IsSymm := by
  obtain ⟨c', a', v', S', h1, h2, e⟩ := (w294847 m1).1 h
  obtain ⟨-, rfl, -, rfl⟩ := (w108492 _ _ _ _ _ _ _ _ m1).1 e
  exact ⟨h1, h2⟩
theorem w993607 : v ∈ v527400 𝔨 ↔ v602622 0 0 v 0 ∈ 𝔨 := ⟨fun h => Submodule.span_le (p := 𝔨.toSubmodule.comap
  (w906864 ℚ m1 ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)) |>.2 (fun _ h => h) h, fun h => Submodule.subset_span h⟩
theorem w746400 : S ∈ v638756 𝔨 ↔ v602622 0 0 0 S ∈ 𝔨 := ⟨fun h => Submodule.span_le (p := 𝔨.toSubmodule.comap
  (w906864 ℚ m1 ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _)) |>.2 (fun _ h => h) h, fun h => Submodule.subset_span h⟩
theorem w058410 (hp : ∀ A ∈ 𝔨, w155687 A) : a ∈ v918797 𝔨 ↔ v602622 0 a 0 0 ∈ 𝔨 := ⟨fun h => (LieSubalgebra.lieSpan_le
  (K := ⟨𝔨.toSubmodule.comap (w906864 ℚ m1 ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _), fun {x y} hx hy => by
    have h1 : ⁅v602622 0 x 0 0, v602622 0 y 0 0⁆ ∈ 𝔨 := 𝔨.lie_mem hx hy
    rw [w474558 _ _ _ _ _ _ m1 (w240889 m1 (hp (v602622 0 x 0 0) hx)).1 (w240889 m1 (hp (v602622 0 y 0 0) hy)).1] at h1
    simp only [Matrix.mul_zero, smul_zero, sub_zero, add_zero, w580215] at h1
    exact h1⟩)).2 (fun _ h => h) h, fun h => LieSubalgebra.subset_lieSpan h⟩
theorem w582376 (hp : ∀ A ∈ 𝔨, w155687 A) (hw : v599993 g r ∈ 𝔨.normalizer) (h : v602622 c a v S ∈ 𝔨) :
    v602622 c a 0 0 ∈ 𝔨 ∧ v ∈ v527400 𝔨 ∧ S ∈ v638756 𝔨 := by
  have key : ∀ c a v S, v602622 c a v S ∈ 𝔨 → v602622 0 0 v ((2 : ℚ) • S) ∈ 𝔨 := fun c a v S h => by
    have h1 := (𝔨.mem_normalizer_iff' _).1 hw _ h
    rw [v599993, w474558 _ _ _ _ _ _ m1 (w240889 m1 (hp _ h)).1 w770359] at h1
    simpa only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero, zero_add, w580215, one_smul, mul_one] using h1
  have h1 := key _ _ _ _ h
  have h2 := 𝔨.sub_mem (key _ _ _ _ h1) h1
  rw [w979114 _ _ _ _ _ _ _ _ m1, two_smul ℚ (_ • S), add_sub_cancel_right, sub_self, sub_self, sub_self] at h2
  have h3 := 𝔨.sub_mem h1 h2
  rw [w979114 _ _ _ _ _ _ _ _ m1, sub_self, sub_self, sub_self, sub_zero] at h3
  have h4 := (Submodule.smul_mem_iff _ two_ne_zero).1 ((w746400 m1).2 h2)
  have h5 := 𝔨.sub_mem (𝔨.sub_mem h h3) ((w746400 m1).1 h4)
  simp only [w979114 _ _ _ _ _ _ _ _ m1, sub_self, sub_zero] at h5
  exact ⟨h5, (w993607 m1).2 h3, h4⟩
theorem w635760 (h : v602622 c a 0 0 ∈ 𝔨) (w573381 : v ∈ v527400 𝔨) (hS : S ∈ v638756 𝔨) : v602622 c a v S ∈ 𝔨 := by
  simpa only [w659188 _ _ _ _ _ _ _ _ m1, add_zero, zero_add] using
    𝔨.add_mem (𝔨.add_mem h ((w993607 m1).1 w573381)) ((w746400 m1).1 hS)
def w043171 (p : Submodule ℚ ℚ) (q : Submodule ℚ (v460876 g ℚ)) (s : Submodule ℚ (w772616 g r ℚ)) : Submodule ℚ (v460876 (g + r) ℚ) :=
  (p.prod (q.prod (s.prod ⊤))).map (w906864 ℚ m1)
theorem w778801 {p q s} {A : v460876 (g + r) ℚ} : A ∈ w043171 m1 p q s ↔ ∃ c ∈ p, ∃ a ∈ q, ∃ v ∈ s, ∃ S, v602622 c a v S = A :=
  ⟨fun ⟨x, h, e⟩ => ⟨_, h.1, _, h.2.1, _, h.2.2.1, _, e⟩,
    fun ⟨c, h1, a, h2, v, h3, S, e⟩ => ⟨(c, a, v, S), ⟨h1, h2, h3, trivial⟩, e⟩⟩

variable (w066881 : w867821) {γ : v460876 g ℚ} (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : w772616 g r ℚ) {s : w599178 r ℚ} (hs : s.IsSymm)
include w066881 hγ hs
omit m1 in
theorem w679962 : v879467 (v453658 γ b s) := (((w066881 g r).1 ℚ).1 _).2 ⟨γ, hγ, b, s, hs, rfl⟩
omit m1 in
theorem w580742 (c : ℚ) (ha : w238469 a) (v : w772616 g r ℚ) (S : w599178 r ℚ) : v453658 γ b s * v602622 c a v S * (v453658 γ b s)⁻¹ =
    v602622 c (γ * a * γ⁻¹) (γ * v - γ * a * γ⁻¹ * b + c • b)
      (S + w601501 b (γ * v) - (2 : ℚ)⁻¹ • w601501 b (γ * a * γ⁻¹ * b) + (2 * c) • s) := by
  rw [(((w066881 g r).1 ℚ).2.2 γ hγ b s).2.2 c a v S ha, mul_nonsing_inv_cancel_right _ _ (w315547 (w679962 w066881 hγ b hs))]
omit m1 in
theorem w186896 (c : ℚ) (v : w772616 g r ℚ) (S : w599178 r ℚ) : v453658 γ b s * v602622 c 0 v S * (v453658 γ b s)⁻¹ =
    v602622 c 0 (γ * v + c • b) (S + w601501 b (γ * v) + (2 * c) • s) := by
  simp only [w580742 w066881 hγ b hs c w770359, Matrix.mul_zero, Matrix.zero_mul, sub_zero, w580215, smul_zero]
theorem v037707 (hp : ∀ A ∈ 𝔨, w155687 A) (w391106 : w773707 (v453658 γ b s) 𝔨 𝔪) (h : v602622 c a v S ∈ 𝔪) : ∃ v' S',
    v602622 c (γ⁻¹ * a * γ) v' S' ∈ 𝔨 ∧ v602622 c (γ⁻¹ * a * γ) v' S' = (v453658 γ b s)⁻¹ * v602622 c a v S * v453658 γ b s ∧
      (c = 0 → a = 0 → v' = γ⁻¹ * v ∧ (v = 0 → S' = S)) := by
  have hu := w315547 (w679962 w066881 hγ b hs)
  have hu' := SymplecticGroup.symplectic_det hγ
  have h1 := (w391106 ((v453658 γ b s)⁻¹ * v602622 c a v S * v453658 γ b s)).2 (by rwa [w938256 hu])
  obtain ⟨c', a', v', S', h2, -, e⟩ := (w294847 m1).1 (hp _ h1)
  have e1 := w938256 hu (v602622 c a v S)
  rw [e, w580742 w066881 hγ b hs c' h2] at e1
  have e2 : v602622 c' a' v' S' = v602622 c a' v' S' :=
    (w108492 _ _ _ _ _ _ _ _ m1).2 ⟨((w108492 _ _ _ _ _ _ _ _ m1).1 e1).1, rfl, rfl, rfl⟩
  have w694113 := w938256 hu (v602622 c a v S)
  rw [e, e2, w580742 w066881 hγ b hs c h2, w108492 _ _ _ _ _ _ _ _ m1] at w694113
  obtain ⟨-, a1, a2, a3⟩ := w694113
  have w560602 : γ⁻¹ * a * γ = a' := by
    rw [← a1, Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hu', nonsing_inv_mul_cancel_left _ _ hu']
  rw [w560602]
  refine ⟨v', S', e2 ▸ e ▸ h1, (e.trans e2).symm, ?_⟩
  rintro rfl rfl
  simp only [a1, Matrix.zero_mul, sub_zero, zero_smul, add_zero, w580215, smul_zero, mul_zero] at a2 a3
  refine ⟨by rw [← a2, nonsing_inv_mul_cancel_left _ _ hu'], fun h0 => ?_⟩
  rwa [a2, h0, w580215, add_zero] at a3

end w228282.w556393

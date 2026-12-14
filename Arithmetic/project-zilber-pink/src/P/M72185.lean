import P.M84995
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w556393
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {k m n : Type}
theorem push {V : Type} [AddCommGroup V] [Module ℚ V] {U : Submodule ℚ (Matrix m n ℚ)} {N : ℕ} (h : w591806 U N)
    (Ψ : Matrix m n ℚ →ₗ[ℚ] V) {s : Set V} (hs : ∀ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) → w973183 ℚ B ∈ U → Ψ (w973183 ℚ B) ∈ s) :
    ∀ A ∈ U, Ψ A ∈ Submodule.span ℚ s := fun _ hA => Submodule.span_le (p := (Submodule.span ℚ s).comap Ψ) |>.2
  (by rintro _ ⟨hB, B, h1, rfl⟩; exact Submodule.subset_span (hs B h1 hB)) (h hA)
theorem w844737 [Fintype m] {A : Matrix k m ℤ} {B : Matrix m n ℤ} {X Y : ℕ} (h : ∀ i j, |A i j| ≤ X)
    (h' : ∀ i j, |B i j| ≤ Y) (i j) : |(A * B) i j| ≤ (Fintype.card m * (X * Y) : ℕ) := w547074 (h i) fun l => h' l j
theorem w262487 [Fintype m] [Fintype n] {A B : Matrix m n ℤ} {X Y : ℕ} (h : ∀ i j, |A i j| ≤ X)
    (h' : ∀ i j, |B i j| ≤ Y) : |(Aᵀ * B).trace| ≤ (Fintype.card (m × n) * (X * Y) : ℕ) :=
  w305027 A B ▸ w547074 (fun _ => h _ _) fun _ => h' _ _
theorem w928770 [Fintype m] {A : Matrix k m ℝ} {B : Matrix m n ℝ} {X Y : ℝ} (h : ∀ i j, |A i j| ≤ X)
    (h' : ∀ i j, |B i j| ≤ Y) (i j) : |(A * B) i j| ≤ Fintype.card m * (X * Y) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (X * Y) fun l _ => ?_).trans_eq (by simp))
  rw [abs_mul]
  exact mul_le_mul (h i l) (h' l j) (abs_nonneg _) ((abs_nonneg _).trans (h i l))
def w007497 : Matrix m n ℚ →ₗ[ℚ] Matrix m n ℝ := (Algebra.linearMap ℚ ℝ).mapMatrix
theorem w562637 (x : Matrix m n ℚ) : w343542 x = w007497 x := rfl
theorem w088065 (c : ℚ) (x : Matrix m n ℚ) : w007497 (c • x) = (c : ℝ) • w007497 x := by rw [map_smul, Rat.cast_smul_eq_qsmul]
theorem w706163 {K : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℚ} (h : x ∈ K) : w343542 x ∈ w821985 ℝ K :=
  Submodule.subset_span ⟨x, h, rfl⟩
theorem w133187 {K V : Type} [Field K] [AddCommGroup V] [Module K V] {U : Submodule ℚ (Matrix m n ℚ)} (N : Submodule K V)
    (T : Matrix m n K →ₗ[K] V) (h : ∀ x ∈ U, T (x.map (Rat.cast : ℚ → K)) ∈ N) : ∀ x ∈ w821985 K U, T x ∈ N := fun _ hx =>
  Submodule.span_le (p := N.comap T) |>.2 (Set.image_subset_iff.2 h) hx
theorem w152986 {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℂ} (h : Y ∈ w821985 ℂ U) (c : ℂ) : (c • Y).map re ∈ w821985 ℝ U := by
  induction h using Submodule.span_induction generalizing c with
  | mem Y h =>
    obtain ⟨x, hx, rfl⟩ := h
    exact Set.mem_of_eq_of_mem (Matrix.ext fun i j => by simp [w343542]) ((w821985 ℝ U).smul_mem c.re (w706163 hx))
  | zero => exact Set.mem_of_eq_of_mem (Matrix.ext fun i j => by simp) (w821985 ℝ U).zero_mem
  | add x y _ _ hx hy =>
    exact Set.mem_of_eq_of_mem (by rw [smul_add]; rfl) ((w821985 ℝ U).add_mem (hx c) (hy c))
  | smul a x _ hx => exact smul_smul c a x ▸ hx (c * a)
theorem w091202 {A : Matrix m n ℚ} {B : Matrix m n ℤ} {q Y : ℕ} (h : w308319 ℚ B = (q : ℚ) • A)
    (hA : ∀ i j, |w343542 A i j| ≤ Y) (i j) : |B i j| ≤ (q * Y : ℕ) := by
  have h1 : (B i j : ℚ) = q * A i j := congrFun (congrFun h i) j
  have h0 : |(A i j : ℝ)| ≤ Y := hA i j
  have h2 : |A i j| ≤ Y := by exact_mod_cast h0
  have h3 : |(B i j : ℚ)| ≤ q * Y := by
    rw [h1, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  exact_mod_cast h3
end
theorem w713230 (i j) : |J (Fin g) ℤ i j| ≤ (1 : ℕ) := by
  rcases i with i | i <;> rcases j with j | j <;> simp [J, one_apply] <;> split_ifs <;> simp
theorem w794504 (K : Type) [CommRing K] : w973183 K (J (Fin g) ℤ) = J (Fin g) K := by
  ext (i | i) (j | j) <;> simp [J, one_apply]
theorem w365415 {K K' : Type} [Field K] [Field K'] (f : K →+* K') (x y : w772616 g r K) :
    (w601501 x y).map f = w601501 (x.map f) (y.map f) := by
  have w513829 : (J (Fin g) K).map f = J (Fin g) K' := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
  simp only [w601501, Matrix.map_sub _ (map_sub f), Matrix.map_mul, w513829, transpose_map]
theorem w816794 (x y : w772616 g r ℚ) : w007497 (w601501 x y) = w601501 (w007497 x) (w007497 y) := w365415 (Rat.castHom ℝ) x y
theorem w317025 {B : Submodule ℚ (w772616 g r ℚ)} {L : Sub r} (h : ∀ v ∈ B, ∀ v' ∈ B, w601501 v v' ∈ L) :
    ∀ x ∈ w821985 ℝ B, ∀ y ∈ w821985 ℝ B, w601501 x y ∈ w821985 ℝ L := fun x hx => w133187 _ (w176804 ℝ x) fun y hy =>
  w133187 _ ((w176804 ℝ).flip (w343542 y)) (fun z hz => Set.mem_of_eq_of_mem (w816794 z y).symm (w706163 (h z hz y hy))) x hx

theorem v975481 (l1 : v804937) (w079641 : v972529) (w924829 : w311857) (s1 : v532899) (w624511 : w831177) (w886459 : w005260) (w407511 : w672972) (m1 : w819929) (w066881 : w867821) (w605206 : w537219)
    (g r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ f, Poly f ∧ ∀ (𝔨 𝔪 : Lie (g + r)) T (γ : w467740 g) b s N, s.IsSymm →
      w773707 (v453658 (v886128 γ.1) b s) 𝔨 𝔪 → w591806 𝔪.toSubmodule N → w496948 𝔨 T → v354052 c (v918804 T) → v599993 g r ∈ 𝔨.normalizer →
      w591806 (v918797 𝔨).toSubmodule (f N) ∧ w591806 (v527400 𝔨) (f N) ∧ w591806 (v638756 𝔨) (f N) := by
  obtain ⟨c1, hc1, h4⟩ := w886459 g c hc
  obtain ⟨c2, w009678, h1⟩ := s1 (w613553 g) c1 hc1
  have hc3 : 0 < min (min c1 c2) 1 := by positivity
  obtain ⟨w575353, w962033, hr0⟩ := v040221 s1 w624511 w407511 (w613553 g) (w613553 g) hc3
  obtain ⟨r1, w578995, hr1⟩ := v040221 s1 w624511 w407511 (w613553 g) (Fin r) hc3
  obtain ⟨w085608, w035813, w029106⟩ := w469817 (w043171 (g := g) (r := r) m1 ⊥ ⊤ ⊤)
  obtain ⟨f1, w289013, hf1⟩ := w469817 (w043171 (g := g) (r := r) m1 ⊥ ⊥ ⊤)
  obtain ⟨f2, pf2, hf2⟩ := w469817 (w043171 (g := g) (r := r) m1 ⊥ ⊥ ⊥)
  have w450000 := w035813.comp (w947696 (w613553 (g + r) × w613553 (g + r)))
  have w456038 := w289013.comp (w947696 (w613553 (g + r) × w613553 (g + r)))
  have n0 := Poly.const (Fintype.card (w613553 g))
  refine ⟨_, ((w962033.comp ((Poly.const (Fintype.card (w613553 g × w613553 g))).mul
      ((n0.mul ((n0.mul ((Poly.const 1).mul w450000)).mul (.const 1))).mul w450000))).add
    (w578995.comp ((Poly.const (Fintype.card (w613553 g × Fin r))).mul ((n0.mul ((Poly.const 1).mul w456038)).mul w456038)))).add
    (pf2.comp (w947696 (w613553 (g + r) × w613553 (g + r)))), fun 𝔨 𝔪 T γ b s N hs w391106 hm hN hr hw => ?_⟩
  have hγ := ((w079641 g).2.1 γ).1
  have hu := SymplecticGroup.symplectic_det hγ
  have hp := hN.2.1
  obtain ⟨-, a2, a3, -⟩ := w605206 g r T hN.1
  obtain ⟨t1, -, -, w748634⟩ := a3 𝔨 hp hw
  obtain ⟨n1, w570428, -⟩ := (a2 _ _ _ t1).2.1 (w748634 hN).1
  have w579066 := (h4 _ hr).1
  have w247127 := (w624511 _ Unit c1 _ _ hc1 w579066).1 _ hc3 ((min_le_left _ _).trans (min_le_left _ _))
  have w187560 := (w624511 _ Unit c2 _ _ w009678 (h1 _ _ w579066).2).1 _ hc3 ((min_le_left _ _).trans (min_le_right _ _))
  have w850106 := (w624511 (Fin r) Unit 1 1 (fun _ => 1) one_pos ⟨isSymm_one, fun _ => one_pos, fun i j => by
    rw [one_apply]; split_ifs <;> simp, fun m => by simp [dotProduct, sq]⟩).1 _ hc3 (min_le_right _ _)
  have e := w540013 hm
  have w674330 : γ.1 * γ⁻¹.1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
  have w630743 := SymplecticGroup.mem_iff'.1 γ.2
  have w367541 := SymplecticGroup.mem_iff.1 γ⁻¹.2
  have hz : w973183 ℚ γ⁻¹.1 = (v886128 γ.1)⁻¹ := (w973586 γ).symm
  refine ⟨w799569 (hr0 _ _ _ _ (J _ ℤ) (J _ ℤ) _ {z | w973183 ℚ z ∈ v918797 𝔨 ∧ ∀ i j, |(γ.1 * z * γ⁻¹.1) i j| ≤ w085608 (w091031 (w613553 (g + r) × w613553 (g + r)) N)} _
      w247127 w187560 (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    w799569 (hr1 _ _ _ _ (J _ ℤ) 1 _ {z | w973183 ℚ z ∈ v527400 𝔨 ∧ ∀ i j, |(γ.1 * z) i j| ≤ f1 (w091031 (w613553 (g + r) × w613553 (g + r)) N)} _
      w247127 w850106 (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)), w799569 (fun x hx => ?_) (Nat.le_add_left _ _)⟩
  · have h2 := (w391106 _).1 ((w058410 m1 hp).1 hx)
    rw [w580742 w066881 hγ b hs 0 (t1.1 x hx)] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (w029106 _ _ e) (mulRightLinearMap _ ℚ (v886128 γ.1) ∘ₗ
      mulLeftLinearMap _ ℚ (v886128 γ.1)⁻¹ ∘ₗ w656684 ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (w778801 m1).2 ⟨0, rfl, _, trivial, _, trivial, _, rfl⟩⟩)
    · show x = (v886128 γ.1)⁻¹ * w656684 ℚ _ * v886128 γ.1
      rw [w590076, Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hu, nonsing_inv_mul_cancel_left _ _ hu]
    · obtain ⟨_, rfl, a, -, v, -, S, e1⟩ := (w778801 m1).1 hB'.2
      obtain ⟨v', S', w747348, -⟩ := v037707 m1 w066881 hγ b hs hp w391106 (e1.symm ▸ hB'.1 :)
      have e2 : w973183 ℚ (γ⁻¹.1 * w656684 ℤ B * γ.1) = (v886128 γ.1)⁻¹ * w656684 ℚ (w973183 ℚ B) * v886128 γ.1 := by
        rw [w336280, w336280, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, w590076]
        exact (w058410 m1 hp).2 (w582376 m1 hp hw w747348).1
      · rw [Matrix.mul_assoc, Matrix.mul_assoc _ γ.1, w674330, Matrix.mul_one, ← Matrix.mul_assoc, w674330, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x * J (Fin g) ℤ =
        γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x * γ⁻¹.1) * J (Fin g) ℤ) * γ⁻¹.1ᵀ := by
      conv_lhs => rw [← congrArg₂ (fun A B => A * x * B) w630743 w367541]
      simp only [Matrix.mul_assoc]
    rw [e1, transpose_mul, transpose_mul γ.1ᵀ, transpose_transpose, transpose_transpose, Matrix.mul_assoc,
      trace_mul_comm, Matrix.mul_assoc _ γ.1, Matrix.mul_assoc _ (γ.1 * y)]
    exact w262487 (w844737 (w844737 w713230 hx.2) w713230) hy.2
  · refine ⟨_, (w924829 g _ _ n1).1 _ (w706163 hx), ?_⟩
    have e1 : (w814766 (v918804 T))⁻¹ = -(w040329 (v918804 T) * J (Fin g) ℝ) := Matrix.inv_eq_right_inv (by
      rw [w814766, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (w040329 _), ((l1 g).1 _ hr.1).1, neg_one_mul, mul_neg,
        J_squared, neg_neg])
    rw [e1, w814766, w794504]
    simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
  · have h2 := (w391106 _).1 ((w993607 m1).1 hx)
    rw [w186896 w066881 hγ b hs] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (hf1 _ _ e) (mulLeftLinearMap _ ℚ (v886128 γ.1)⁻¹ ∘ₗ w835325 ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (w778801 m1).2 ⟨0, rfl, 0, rfl, _, trivial, _, rfl⟩⟩)
    · rw [LinearMap.comp_apply, w866828, zero_smul, add_zero]
      exact (nonsing_inv_mul_cancel_left _ _ hu).symm
    · obtain ⟨_, rfl, _, rfl, v, -, S, e1⟩ := (w778801 m1).1 hB'.2
      obtain ⟨v', S', w747348, -, w583709⟩ := v037707 m1 w066881 hγ b hs hp w391106 (e1.symm ▸ hB'.1 :)
      have e2 : w973183 ℚ (γ⁻¹.1 * w835325 ℤ B) = (v886128 γ.1)⁻¹ * w835325 ℚ (w973183 ℚ B) := by rw [w336280, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, w866828, ← (w583709 rfl rfl).1]
        exact (w582376 m1 hp hw w747348).2.1
      · rw [← Matrix.mul_assoc, w674330, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x = γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, w630743]
    rw [Matrix.mul_one, e1, transpose_mul γ.1ᵀ, transpose_transpose, Matrix.mul_assoc]
    exact w262487 (w844737 w713230 hx.2) hy.2
  · refine ⟨_, Submodule.neg_mem _ (w570428 x hx).1, ?_⟩
    rw [w814766, w794504, w973183, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc (J _ _)]
  · have h2 := (w391106 _).1 ((w746400 m1).1 hx)
    rw [w186896 w066881 hγ b hs] at h2
    simp only [Matrix.mul_zero, zero_smul, add_zero, w580215, mul_zero] at h2
    refine Set.mem_of_eq_of_mem (w397738 0 0 0 x).symm (push (hf2 _ _ e) (w785456 ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (w778801 m1).2 ⟨0, rfl, 0, rfl, 0, rfl, _, rfl⟩⟩)
    obtain ⟨_, rfl, _, rfl, _, rfl, S, e1⟩ := (w778801 m1).1 hB'.2
    obtain ⟨v', S', w747348, -, w583709⟩ := v037707 m1 w066881 hγ b hs hp w391106 (e1.symm ▸ hB'.1 :)
    refine ⟨?_, w785456 ℤ B, fun i j => hB _ _, rfl⟩
    rw [← e1, w397738, ← (w583709 rfl rfl).2 rfl]
    exact (w582376 m1 hp hw w747348).2.2

end w228282.w556393

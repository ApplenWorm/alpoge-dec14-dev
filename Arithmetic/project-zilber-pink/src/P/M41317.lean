import P.M07759
import P.M96978
import P.M78870
set_option autoImplicit false
noncomputable section

section
namespace w228282.w642562.w172155
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w052118 v996760 w925139 v017302 w468274 w177209)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
open w810138.w527224 (v574918 v657442 w977481 w590911 w385141 w488775 v074912 w965520 v132272 w364621 w080832 v782116 w617739 w046834 v163401 w849500 w383030 v166931 w892296 w239502)
variable {g r M m n : ℕ}
open NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem w402406 {A : v460876 (g + r) ℚ} (h : w155687 A) :
    A ∈ Submodule.span ℚ {x | w155687 x ∧ ∃ B : v460876 (g + r) ℤ, (∀ i j, |B i j| ≤ 2) ∧ v886128 B = x} := by
  obtain ⟨h1, c, h2⟩ := h
  let W : v460876 (g + r) ℤ := diagonal (Sum.elim 1 (-1))
  have w247127 : w238469 (v886128 W) := by
    ext (i | i) (j | j) <;> simp [W, v886128, J, diagonal_map, one_apply] <;> split_ifs <;> simp
  have w187560 : ∀ j, v886128 W *ᵥ low ℚ g j = low ℚ g j := fun j => by simp [W, v886128, low, diagonal_map]
  have w850106 : ∀ i j, |W i j| ≤ 2 := by
    rintro (i | i) (j | j) <;> simp only [W, diagonal_apply] <;> split_ifs <;> simp
  have w031389 := J_squared (Fin (g + r)) ℚ
  have w542547 : v886128 (J (Fin (g + r)) ℤ) = J (Fin (g + r)) ℚ := by ext (i | i) (j | j) <;> simp [v886128, J, one_apply]
  obtain ⟨s, hs⟩ : ∃ s, J (Fin (g + r)) ℚ * (A - c • v886128 W) = s := ⟨_, rfl⟩
  have s1 : sᵀ = s := by
    rw [← hs, transpose_mul, J_transpose, transpose_sub, transpose_smul, mul_neg, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left w247127]
    module
  have s2 : ∀ p j, s p (.inl (Fin.natAdd g j)) = 0 := fun p j => by
    have : s *ᵥ low ℚ g j = 0 := by rw [← hs, ← mulVec_mulVec, sub_mulVec, smul_mulVec, h2, w187560, sub_self, mulVec_zero]
    rw [low, mulVec_single_one] at this
    exact congrFun this p
  have e1 : s = ∑ p, ∑ q, s p q • single p q (1 : ℚ) := (matrix_eq_sum_single s).trans (by simp)
  have e : s + s = ∑ p, ∑ q, s p q • (single p q (1 : ℚ) + single q p 1) := by
    have e2 := congrArg transpose e1
    simp only [transpose_sum, transpose_smul, transpose_single, s1] at e2
    simp only [smul_add, Finset.sum_add_distrib]
    rw [← e1, ← e2]
  have eA : A = c • v886128 W + (-2⁻¹ : ℚ) • (J (Fin (g + r)) ℚ * (s + s)) := by
    rw [← hs, mul_add, ← mul_assoc, w031389, neg_mul, one_mul]; module
  rw [eA, e, Finset.mul_sum]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨w247127, 1, fun j => by rw [w187560, one_smul]⟩, W, w850106, rfl⟩))
    (Submodule.smul_mem _ _ (sum_mem fun p _ => ?_))
  rw [Finset.mul_sum]
  refine sum_mem fun q _ => ?_
  rw [mul_smul_comm]
  by_cases z : s p q = 0
  · rw [z, zero_smul]; exact zero_mem _
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨?_, 0, fun j => ?_⟩,
    J (Fin (g + r)) ℤ * (single p q 1 + single q p 1), fun a b => ?_, ?_⟩)
  · unfold w238469
    rw [transpose_mul, J_transpose, transpose_add, transpose_single, transpose_single, add_comm (single q p _), mul_assoc,
      neg_mul, w031389, ← mul_assoc, w031389]
    simp
  · have a : q ≠ .inl (Fin.natAdd g j) := fun e => z (e ▸ s2 p j)
    have b : p ≠ .inl (Fin.natAdd g j) := fun e => z ((congrFun (congrFun s1 p) q).symm.trans (e ▸ s2 q j))
    have z0 : (single p q (1 : ℚ) + single q p 1) *ᵥ low ℚ g j = 0 := by
      rw [low, mulVec_single_one]
      funext x
      simp [single_apply, a, b]
    rw [← mulVec_mulVec, zero_smul, z0, mulVec_zero]
  · have k : ∀ p q, |(J (Fin (g + r)) ℤ * single p q (1 : ℤ) : v460876 (g + r) ℤ) a b| ≤ 1 := fun p q => by
      by_cases e : b = q
      · rw [e, mul_single_apply_same, mul_one]
        rcases a with a | a <;> rcases p with p | p <;> simp [J, one_apply] <;> split_ifs <;> simp
      · simp [e]
    rw [mul_add, Matrix.add_apply]
    linarith [abs_add_le ((J (Fin (g + r)) ℤ * single p q (1 : ℤ) : v460876 (g + r) ℤ) a b)
      ((J (Fin (g + r)) ℤ * single q p (1 : ℤ) : v460876 (g + r) ℤ) a b), k p q, k q p]
  · rw [show v886128 (J (Fin (g + r)) ℤ * (single p q 1 + single q p 1)) = v886128 (J (Fin (g + r)) ℤ) *
      v886128 (single p q 1 + single q p 1) from Matrix.map_mul (f := Int.castRingHom ℚ), w542547]
    congr 1
    ext x y
    simp [v886128, single_apply, apply_ite (Int.cast : ℤ → ℚ)]
open w228282.w642562.G in
theorem w450089 (l : w326116) (g r : ℕ) : ∃ 𝔥 : Lie ((g + g) + (r + r)), w117227 𝔥 2 ∧ (∀ T ∈ w982834 g r, w228282.w668408 𝔥 (w228578 T T)) ∧
    ∀ S ∈ w982834 g r, ∀ S' ∈ w982834 g r, w228282.w668408 𝔥 (w228578 S S') → S' ∈ w228282.v460018 ⊥ S := by
  obtain ⟨𝔭, p1, p2⟩ := (l.w556812 g r).2.1
  let d : v460876 (g + r) ℚ →ₗ[ℚ] v460876 ((g + g) + (r + r)) ℚ :=
    ⟨⟨fun a => v388347 fun _ => a, fun a b => w585479 fun s t => by simp only [w872051, w071019]; split_ifs <;> simp⟩,
      fun c a => w585479 fun s t => by simp only [w501486, w071019]; split_ifs <;> simp⟩
  have w293545 : ∀ a b, d (a * b) = d a * d b := fun a b => w585479 fun s t => by
    change w582664 s t (v388347 fun _ => a * b) = w582664 s t ((v388347 fun _ => a) * v388347 fun _ => b)
    rw [w796968, w071019, w071019]; split_ifs <;> simp
  have gb : ∀ {S S' : w300491 (g + r)}, S ∈ w982834 g r → S' ∈ w982834 g r →
      w228578 S S' ∈ w982834 _ _ ∧ w779923 (w228578 S S') = v388347 fun j => cond j (w779923 S') (w779923 S) := fun x y =>
    ⟨((l.w055765 _ r _ r).1 _ _).1.2 ⟨x, y⟩, ((l.w055765 _ r _ r).1 _ _).2.2 (((l.w055765 _ r _ r).1 _ _).1.2 ⟨x, y⟩)⟩
  refine ⟨w249103 (fun A => ∃ a ∈ 𝔭, A = d a) ⟨0, zero_mem _, (map_zero d).symm⟩
    (by rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩; exact ⟨_, add_mem h k, (map_add d a b).symm⟩)
    (by rintro c _ ⟨a, h, rfl⟩; exact ⟨_, 𝔭.smul_mem c h, (map_smul d c a).symm⟩)
    (by rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩; exact ⟨a * b - b * a, 𝔭.lie_mem h k, by rw [map_sub, w293545, w293545]⟩),
    ⟨1, w893815, ?_⟩, fun T hT => ⟨(gb hT hT).1, ?_, w971400.2 fun f => ?_⟩, fun S hS S' hS' h => ⟨hS', w971400.2 fun f => ?_⟩⟩
  · rintro _ ⟨a, h, rfl⟩
    refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap d _)).2 ?_ (w402406 ((p1 a).1 h)))
    rintro _ ⟨h1, B, h2, rfl⟩
    refine Submodule.mem_comap.2 (Submodule.subset_span ?_)
    refine ⟨⟨_, (p1 _).2 h1, rfl⟩, v388347 fun _ => B, fun x y => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := (G.v297605 g r).surjective x
      obtain ⟨y, rfl⟩ := (G.v297605 g r).surjective y
      have k : ∀ s t x y, |v388347 (fun _ => B) (w070244 s x) (w070244 t y)| ≤ (2 : ℕ) := fun s t x y => by
        rw [show v388347 (fun _ => B) (w070244 s x) (w070244 t y) = _ from congrFun (congrFun (w071019 s t fun _ => B) x) y]
        split_ifs
        exacts [h2 x y, by simp]
      rcases x with x | x <;> rcases y with y | y
      exacts [k false false x y, k false true x y, k true false x y, k true true x y]
    · rw [_root_.inv_one, show v886128 (1 : w467740 ((g + g) + (r + r))).1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
        one_mul, mul_one]
      exact w212386 _ Int.cast_zero _
  · rintro _ ⟨a, h, rfl⟩
    obtain ⟨c, hc⟩ := G.w294847.1 ((p1 a).1 h)
    exact (G.w294847 (g := g + g) (r := r + r)).2 ⟨c, w414830 (A := fun _ => a) fun _ => hc⟩
  · rw [(gb hT hT).2, w212386 _ (map_zero f)]
    exact ⟨_, w971400.1 (p2 T hT).1.2.2 f, rfl⟩
  · obtain ⟨a, -, e⟩ := w971400.1 h.2.2 f
    rw [(gb hS hS').2, w212386 _ (map_zero f)] at e
    have k : ∀ s, (cond s (w779923 S') (w779923 S)).map f = a := fun s =>
      ((w071019 s s _).trans (if_pos rfl)).symm.trans ((congrArg (w582664 s s) e).trans ((w071019 s s fun _ => a).trans (if_pos rfl)))
    rw [Matrix.map_sub _ (map_sub f), show (w779923 S').map f = a from k true, show (w779923 S).map f = a from k false, sub_self]
    exact zero_mem _
theorem w355722 (w123711 : w486896) (l : w326116) (g r : ℕ) : ∃ N : ℕ, N = 2 ∧ ∀ (𝔲 : Sub r) (γ : w467740 (g + r)) (X : ℝ), w419489 γ →
    N ≤ X → ∀ T ∈ w982834 g r, w775760 𝔲 X T (v089970 γ.1 T) := by
  obtain ⟨𝔥, hN, a0, hh⟩ := w450089 l g r
  refine ⟨2, rfl, fun 𝔲 γ X hγ hX T hT => ?_⟩
  obtain ⟨δ, d1, -, d2⟩ := (l.w055765 g r g r).2.1 1 γ (fun j => one_mulVec _) hγ
  simp only [v834731] at d2
  obtain ⟨w643958, w391106⟩ := w648601 (g := g + g) (r := r + r) w123711 δ 𝔥
  obtain ⟨s1, -, w624511⟩ := w120770 w123711 l d1 w391106
  refine ⟨w643958, 2, hX, d2 T hT T hT ▸ (w624511 _ (a0 T hT).1).2.1 (a0 T hT), s1 2 hN, fun T₀ h₀ T'' h1 h => ?_⟩
  have i := w208700 l hγ
  have m := w893910 w123711 l i h1
  have e := w303234 w123711 l i h1
  rw [inv_inv] at e
  generalize v089970 γ⁻¹.1 T'' = S' at m e
  subst e
  have b := ((w120770 w123711 l (w208700 l d1) (w066414 δ w391106)).2.2 _ h.1).2.1 h
  rw [← d2 T₀ h₀.1 S' m, w303234 w123711 l d1 (((l.w055765 g r g r).1 _ _).1.2 ⟨h₀.1, m⟩)] at b
  refine ((w120770 w123711 l hγ (w905032 w123711 l hγ 𝔲 hT)).2.2 T hT).2.2.1.le (Set.mem_image_of_mem _ ⟨m, ?_⟩)
  rw [← sub_add_sub_cancel _ (w779923 T₀)]
  exact add_mem (w819045 bot_le (hh T₀ h₀.1 S' m b).2) (w819045 le_sup_right h₀.2)
theorem w818202 (g r M : ℕ) : ∃ (m : ℕ) (I : w611616 g r M m), m = 4 * (Fintype.card (w247873 g r M) + 1) ∧
    ∀ (F : Type) (z ζ χ χ' : F) (u u' ρ ρ' : w247873 g r M → F),
    ∃ ξ : Fin m → F, ξ I.z = z ∧ ξ I.ζ = ζ ∧ ξ I.χ = χ ∧ ξ I.χ' = χ' ∧ (∀ c, ξ (I.u c) = u c) ∧
      (∀ c, ξ (I.u' c) = u' c) ∧ (∀ c, ξ (I.ρ c) = ρ c) ∧ (∀ c, ξ (I.ρ' c) = ρ' c) ∧
      ∀ W : F → Prop, W z → W ζ → W χ → W χ' → (∀ c, W (u c)) → (∀ c, W (u' c)) → (∀ c, W (ρ c)) →
        (∀ c, W (ρ' c)) → ∀ i, W (ξ i) := by
  let e := Fintype.equivFin (Fin 4 × Option (w247873 g r M))
  refine ⟨_, ⟨e (0, none), e (1, none), e (2, none), e (3, none), fun c => e (0, some c), fun c => e (1, some c),
    fun c => e (2, some c), fun c => e (3, some c)⟩,
    by rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin], fun F z ζ χ χ' u u' ρ ρ' =>
    ⟨fun i => (e.symm i).2.elim (![z, ζ, χ, χ'] (e.symm i).1) (![u, u', ρ, ρ'] (e.symm i).1), by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
  intro W h1 h2 h3 h4 h5 w911673 h7 w376869 i
  obtain ⟨⟨a, o⟩, rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply]
  fin_cases a <;> cases o <;> simp [*]
theorem w382329 {A : ℝ} (h : 2 ≤ A) : ∃ a : ℕ, a = ⌈A⌉₊ ∧ 2 ≤ a ∧ A ≤ a ∧ ∀ e N : ℕ, N ≤ a ^ e → (N : ℝ) ≤ A ^ (2 * e) := by
  have a1 := Nat.le_ceil A
  have a2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ A)
  refine ⟨⌈A⌉₊, rfl, by exact_mod_cast h.trans a1, a1, fun e N hN => ?_⟩
  rw [pow_mul]
  exact le_trans (by exact_mod_cast hN) (pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith : (⌈A⌉₊ : ℝ) ≤ A ^ 2) e)
end w228282.w642562.w172155
end

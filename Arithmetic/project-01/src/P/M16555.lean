import Mathlib
set_option autoImplicit false

noncomputable section
namespace w675311.B.w027281
open MvPolynomial Set
open IntermediateField (adjoin)
open Filter hiding map map_map map_id

section
variable {σ k R S J : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
theorem w443571 {f : MvPolynomial σ k} {m : ℕ} (h : f.IsHomogeneous m) (c : R) (y : σ → R) : aeval (c • y) f = c ^ m * aeval y f := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α u => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← h.degree_eq_sum_deg_support u]
  ring

theorem w255389 {G : J → MvPolynomial σ k} {c : R} {y : σ → R} {l : σ} (w679534 : y l = 1)
    (hx : ∀ (f : MvPolynomial σ k) m, f.IsHomogeneous m → aeval (c • y) f = 0 → ∃ e : ℕ, X l ^ e * f ∈ Ideal.span (range G))
    {w : σ → S} (hw : ∀ j, aeval w (G j) = 0) (wl : w l = 1) (f : MvPolynomial σ k) (z : aeval y f = 0) : aeval w f = 0 := by
  obtain ⟨h, e⟩ : ∃ h, h = ∑ m ∈ Finset.range (f.totalDegree + 1), X l ^ (f.totalDegree - m) * homogeneousComponent m f := ⟨_, rfl⟩
  have a : h.IsHomogeneous f.totalDegree := e ▸ .sum _ _ _ fun m u => by
    have := (isHomogeneous_X_pow l (f.totalDegree - m)).mul (homogeneousComponent_isHomogeneous m f)
    rwa [Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.1 u))] at this
  have b : ∀ (T : Type) [CommRing T] [Algebra k T] (v : σ → T), v l = 1 → aeval v h = aeval v f := fun T _ _ v u => by
    conv_rhs => rw [← f.sum_homogeneousComponent]
    simp only [e, map_sum, map_mul, map_pow, aeval_X, u, one_pow, one_mul]
  obtain ⟨n, m⟩ := hx h _ a (by rw [w443571 a, b R y w679534, z, mul_zero])
  have : aeval w (X l ^ n * h) = 0 := (Ideal.span_le.2 (range_subset_iff.2 hw) : _ ≤ RingHom.ker (aeval w : _ →ₐ[k] S)) m
  rwa [map_mul, map_pow, aeval_X, wl, one_pow, one_mul, b S w wl] at this

theorem v807956 (g : MvPolynomial σ k) {Y : Option σ → R} {Z : Option σ → S} (h : ∀ f : MvPolynomial σ k, aeval (Y ∘ some) f = 0 → aeval (Z ∘ some) f = 0)
    (hY : aeval (Y ∘ some) g * Y none = 1) (w512847 : aeval (Z ∘ some) g * Z none = 1) (F : MvPolynomial (Option σ) k) (z : aeval Y F = 0) :
    aeval Z F = 0 := by
  obtain ⟨n, f, e⟩ : ∃ (n : ℕ) (f : MvPolynomial σ k), ∀ (T : Type) [CommRing T] [Algebra k T] (V : Option σ → T),
      aeval (V ∘ some) g * V none = 1 → aeval (V ∘ some) g ^ n * aeval V F = aeval (V ∘ some) f := by
    clear z
    induction F using MvPolynomial.induction_on with
    | C a => exact ⟨0, C a, fun T _ _ V _ => by simp⟩
    | add p q a b =>
      obtain ⟨n, f, a⟩ := a
      obtain ⟨n', f', b⟩ := b
      exact ⟨n + n', g ^ n' * f + g ^ n * f', fun T _ _ V u => by
        simp only [map_add, map_mul, map_pow, ← a T V u, ← b T V u]; ring⟩
    | mul_X p o a =>
      obtain ⟨n, f, a⟩ := a
      cases o with
      | none => exact ⟨n + 1, f, fun T _ _ V u => by
          rw [map_mul, aeval_X, ← a T V u]; linear_combination aeval (V ∘ some) g ^ n * aeval V p * u⟩
      | some i => exact ⟨n, f * X i, fun T _ _ V u => by rw [map_mul, map_mul, aeval_X, aeval_X, ← a T V u, mul_assoc]; rfl⟩
  have := (e S Z w512847).trans (h f (by rw [← e R Y hY, z, mul_zero]))
  exact ((IsUnit.of_mul_eq_one _ w512847).pow n).mul_right_eq_zero.1 this

variable {τ : Type} (G : J → MvPolynomial σ k) (g c : MvPolynomial σ k) (l : σ) (a : τ → MvPolynomial σ k) (p : σ → MvPolynomial τ k)
  (q χ : MvPolynomial τ k)
def w357067 : J ⊕ Bool → MvPolynomial (Option σ) k := Sum.elim (fun j => rename some (G j)) fun b => bif b then X (some l) - 1 else rename some g * X none - 1
def w582664 : τ → MvPolynomial (Option σ) k := fun i => rename some (a i) * X none
def v869863 : σ ⊕ Bool → MvPolynomial (Option σ) k := Sum.elim (fun j => X (some j) * bind₁ (w582664 a) q - bind₁ (w582664 a) (p j))
  fun b => bif b then bind₁ (w582664 a) χ else bind₁ (w582664 a) q * (rename some c * X none) - 1
theorem w893267 {B : Type} [CommRing B] (φ : k →+* B) (i) : map φ (w357067 G g l i) = w357067 (fun j => map φ (G j)) (map φ g) l i := by
  obtain i | _ | _ := i <;> simp [w357067, map_rename]
theorem w887660 {B : Type} [CommRing B] (φ : k →+* B) (i) :
    map φ (v869863 c a p q χ i) = v869863 (map φ c) (fun j => map φ (a j)) (fun j => map φ (p j)) (map φ q) (map φ χ) i := by
  have : (fun j => map φ (w582664 a j)) = w582664 fun j => map φ (a j) := _root_.funext fun j => by simp [w582664, map_rename]
  obtain i | _ | _ := i <;> simp [v869863, map_rename, map_bind₁, this]
theorem w242191 (Y : Option σ → R) : (∀ i, aeval Y (w357067 G g l i) = 0) ↔
    (∀ j, aeval (Y ∘ some) (G j) = 0) ∧ aeval (Y ∘ some) g * Y none = 1 ∧ Y (some l) = 1 := by
  simp [w357067, aeval_rename, sub_eq_zero]
theorem w985319 (Y : Option σ → R) {t : τ → R} (h : (fun i => aeval (Y ∘ some) (a i) * Y none) = t) : (∀ i, aeval Y (v869863 c a p q χ i) = 0) ↔
    (∀ j, Y (some j) * aeval t q = aeval t (p j)) ∧ aeval t q * (aeval (Y ∘ some) c * Y none) = 1 ∧ aeval t χ = 0 := by
  have : (fun j => aeval Y (w582664 a j)) = t := h ▸ _root_.funext fun j => by simp [w582664, aeval_rename]
  simp [v869863, aeval_rename, aeval_bind₁, sub_eq_zero, this]
end

variable {σ κ Ω : Type} [Field Ω]
theorem v357555 (y : Ω) : ∀ᶠ T : Finset Ω in atTop, ∀ A : Subring Ω, ↑T ⊆ (A : Set Ω) → y ∈ A :=
  (eventually_ge_atTop {y}).mono fun _ h _ u => u (h (Finset.mem_singleton_self y))
theorem w384715 (P : MvPolynomial σ Ω) : ∀ᶠ T : Finset Ω in atTop, ∀ A : Subring Ω, ↑T ⊆ (A : Set Ω) → ∃ P₀, map A.subtype P₀ = P := by
  refine ((eventually_all_finset P.support).2 fun α _ => v357555 (P.coeff α)).mono fun T h A u => ?_
  rw [P.as_sum]
  exact (map A.subtype).range.sum_mem fun α m => ⟨monomial α ⟨_, h α m A u⟩, map_monomial _ _ _⟩
theorem w124419 [Fintype κ] {H : κ → MvPolynomial σ Ω} {F : MvPolynomial σ Ω} (h : F ∈ Ideal.span (range H)) : ∀ᶠ T : Finset Ω in atTop,
    ∀ A : Subring Ω, ↑T ⊆ (A : Set Ω) → ∀ (H₀ : κ → MvPolynomial σ A) F₀, (∀ i, map A.subtype (H₀ i) = H i) → map A.subtype F₀ = F →
      F₀ ∈ Ideal.span (range H₀) := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
  refine (eventually_all.2 fun i => w384715 (c i)).mono fun T h A u H₀ F₀ a b => ?_
  choose c₀ hc using fun i => h i A u
  exact Ideal.mem_span_range_iff_exists_fun.2 ⟨c₀, map_injective A.subtype A.subtype_injective (by simp only [map_sum, map_mul, a, b, hc])⟩

variable {R : Type} [Field R] [Algebra Ω R]
theorem den [Fintype κ] {y : σ → R} (h : adjoin Ω (range y) = ⊤) (v : κ → R) :
    ∃ (g : MvPolynomial σ Ω) (a : κ → MvPolynomial σ Ω), aeval y g ≠ 0 ∧ ∀ i, v i * aeval y g = aeval y (a i) := by
  classical
  have : ∀ i, ∃ r s : MvPolynomial σ Ω, aeval y s ≠ 0 ∧ v i * aeval y s = aeval y r := fun i => by
    obtain ⟨r, s, e⟩ := (IntermediateField.mem_adjoin_range_iff Ω y (v i)).1 (h.ge trivial)
    by_cases z : aeval y s = 0
    · exact ⟨0, 1, by simp, by simp [e, z]⟩
    · exact ⟨r, s, z, by rw [e, div_mul_cancel₀ _ z]⟩
  choose r s h1 h2 using this
  refine ⟨∏ i, s i, fun i => r i * ∏ j ∈ Finset.univ.erase i, s j, by rw [_root_.map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => h1 i,
    fun i => by rw [← Finset.mul_prod_erase _ s (Finset.mem_univ i), map_mul, map_mul, ← mul_assoc, h2]⟩
theorem v343061 {x : σ → R} {l : σ} (n : x l ≠ 0) (h : adjoin Ω {w | ∃ i j, w = x i / x j} = ⊤) : adjoin Ω (range ((x l)⁻¹ • x)) = ⊤ := by
  refine top_unique (h.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))
  rintro _ ⟨i, j, rfl⟩
  rw [← mul_div_mul_left _ _ (inv_ne_zero n)]
  exact div_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)

variable (Ω) in
def w892023 {J : Type} (G : J → MvPolynomial σ Ω) (x : σ → R) : Prop := (x ≠ 0 ∧ ∀ (f : MvPolynomial σ Ω) (m : ℕ), f.IsHomogeneous m →
  ((∀ l, ∃ e : ℕ, X l ^ e * f ∈ Ideal.span (range G)) ↔ aeval x f = 0)) ∧ adjoin Ω {w | ∃ i j, w = x i / x j} = ⊤
theorem w667821 {J : Type} {G : J → MvPolynomial σ Ω} {x : σ → R} {d : ℕ} (hom : ∀ j, (G j).IsHomogeneous d) (h : w892023 Ω G x) {l : σ}
    (n : x l ≠ 0) : ∃ y : σ → R, y l = 1 ∧ adjoin Ω (range y) = ⊤ ∧ (∀ j, aeval y (G j) = 0) ∧ ∀ (S : Type) [CommRing S] [Algebra Ω S]
      (w : σ → S), (∀ j, aeval w (G j) = 0) → w l = 1 → ∀ f : MvPolynomial σ Ω, aeval y f = 0 → aeval w f = 0 :=
  ⟨(x l)⁻¹ • x, inv_mul_cancel₀ n, v343061 n h.2, fun j => by
    rw [w443571 (hom j), (h.1.2 _ d (hom j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩, mul_zero],
    fun S _ _ w a b => w255389 (c := x l) (y := (x l)⁻¹ • x) (l := l) (inv_mul_cancel₀ n) (fun f m u z => (h.1.2 f m u).2 (by rwa [smul_inv_smul₀ n] at z) l) a b⟩

theorem v044035 {J τ : Type} [IsAlgClosed Ω] [Fintype J] [Fintype σ] [Fintype τ] {d : ℕ} {G : J → MvPolynomial σ Ω} {x : σ → R} {t : τ → R}
    {χ : MvPolynomial τ Ω} (hom : ∀ j, (G j).IsHomogeneous d) (h : w892023 Ω G x) (ht : adjoin Ω (range t) = ⊤) (hχ : aeval t χ = 0) :
    ∃ T : Set Ω, T.Finite ∧ ∀ (A : Subring Ω) (G₀ : J → MvPolynomial σ A) (χ₀ : MvPolynomial τ A) (L R' : Type) [Field L] [Field R']
      [Algebra L R'] (ψ : A →+* L) (x' : σ → R'), T ⊆ A → (fun j => map A.subtype (G₀ j)) = G → map A.subtype χ₀ = χ →
        w892023 L (fun j => map ψ (G₀ j)) x' → ∃ t' : τ → R', adjoin L (range t') = ⊤ ∧ aeval t' (map ψ χ₀) = 0 := by
  obtain ⟨l, n⟩ := Function.ne_iff.1 h.1.1
  obtain ⟨y, w223984, y2, w501625, w822701⟩ := w667821 hom h n
  obtain ⟨q, p, q0, hp⟩ := den ht y
  obtain ⟨g, a, w586492, ha⟩ := den y2 fun o : Option τ => o.elim (aeval t q)⁻¹ t
  obtain ⟨Y, w279962, rfl⟩ : ∃ Y : Option σ → R, aeval y g * Y none = 1 ∧ Y ∘ some = y :=
    ⟨fun o => o.elim (aeval y g)⁻¹ y, mul_inv_cancel₀ w586492, rfl⟩
  have mem : ∀ F, aeval Y F = 0 → F ∈ Ideal.span (range (w357067 G g l)) := fun F z => by
    have e : ∀ F, aeval (fun o => Ideal.Quotient.mkₐ Ω (Ideal.span (range (w357067 G g l))) (X o)) F = 0 ↔ F ∈ Ideal.span (range (w357067 G g l)) :=
      fun F => by
        rw [← comp_aeval_apply, aeval_X_left_apply]
        exact Ideal.Quotient.eq_zero_iff_mem
    obtain ⟨w747348, w583709, w462446⟩ := (w242191 G g l _).1 fun i => (e _).2 (Ideal.subset_span ⟨i, rfl⟩)
    exact (e F).1 (v807956 g (w822701 _ _ w747348 w462446) w279962 w583709 F z)
  have hF := (w985319 (a none) (fun i => a (some i)) p q χ Y (_root_.funext fun i => by
    rw [← ha (some i), mul_assoc, w279962, mul_one]; rfl)).2 ⟨hp, by rw [← ha none, mul_assoc, w279962, mul_one]; exact mul_inv_cancel₀ q0, hχ⟩
  obtain ⟨m, m1, w066881⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top (aeval Y : _ →ₐ[Ω] R))
  obtain ⟨Z, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 m1
  have w512847 : ∀ i, eval Z (w357067 G g l i) = 0 := fun i =>
    (mem_vanishingIdeal_singleton_iff Z _).1 (w066881 ((w242191 G g l Y).2 ⟨w501625, w279962, w223984⟩ i))
  obtain ⟨T, ⟨⟨t1, t2⟩, w823203, w748634⟩, w874698, w673434⟩ := ((((w384715 g).and (w384715 q)).and ((eventually_all.2 fun o => w384715 (a o)).and
    (eventually_all.2 fun j => w384715 (p j)))).and ((eventually_all.2 fun o => v357555 (Z o)).and (eventually_all.2 fun i => w124419 (mem _ (hF i))))).exists
  refine ⟨T, T.finite_toSet, ?_⟩
  rintro A G χ L R' _ _ _ ψ x' u rfl rfl h'
  obtain ⟨g, rfl⟩ := t1 A u
  obtain ⟨q, rfl⟩ := t2 A u
  choose a' w986238 using fun o => w823203 o A u
  choose p' f670928 using fun j => w748634 j A u
  obtain ⟨w617143, w020316, w209388⟩ := (w242191 (fun j => map ψ (G j)) (map ψ g) l (ψ ∘ fun o => ⟨Z o, w874698 o A u⟩)).1 fun i => by
    rw [← w893267, aeval_eq_eval, ← map_eval, A.subtype_injective (a₂ := 0) ((map_eval A.subtype _ _).trans (by
      rw [w893267]; exact w512847 i)), map_zero]
  generalize (ψ ∘ fun o => ⟨Z o, w874698 o A u⟩) = V at w617143 w020316 w209388
  have n' : x' l ≠ 0 := fun z => by
    obtain ⟨e, w⟩ := (h'.1.2 (X l) 1 (isHomogeneous_X L l)).2 ((aeval_X x' l).trans z) l
    have : aeval (V ∘ some) (X l ^ e * X l : MvPolynomial σ L) = 0 :=
      (Ideal.span_le.2 (range_subset_iff.2 w617143) : _ ≤ RingHom.ker (aeval (V ∘ some) : _ →ₐ[L] L)) w
    simp [w209388] at this
  obtain ⟨y', w747348, w583709, w462446, w810668⟩ := w667821 (fun j => (IsHomogeneous.of_map A.subtype_injective (hom j)).map ψ) h' n'
  obtain ⟨Y', w277002, rfl⟩ : ∃ Y : Option σ → R', aeval y' (map ψ g) * Y none = 1 ∧ Y ∘ some = y' :=
    ⟨fun o => o.elim (aeval y' (map ψ g))⁻¹ y', mul_inv_cancel₀ fun z => left_ne_zero_of_mul_eq_one w020316 (w810668 L _ w617143 w209388 _ z), rfl⟩
  obtain ⟨f1, f2, w207706⟩ := (w985319 (map ψ (a' none)) (fun i => map ψ (a' (some i))) (fun j => map ψ (p' j)) (map ψ q) (map ψ χ) Y' rfl).1
    fun i => by
      rw [← w887660]
      exact (Ideal.span_le.2 (range_subset_iff.2 fun o => (congrArg (aeval Y') (w893267 G g l ψ o)).trans
        ((w242191 _ _ l Y').2 ⟨w462446, w277002, w747348⟩ o)) : _ ≤ RingHom.ker ((aeval Y' : _ →ₐ[L] R').toRingHom.comp (map ψ)))
        (w673434 i A u (w357067 G g l) _ (w893267 G g l _) (by simp only [w887660, w986238, f670928]))
  refine ⟨_, top_unique (w583709.ge.trans (IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 fun j => ?_))), w207706⟩
  exact (IntermediateField.mem_adjoin_range_iff L _ _).2 ⟨_, _, eq_div_of_mul_eq (left_ne_zero_of_mul_eq_one f2) (f1 j)⟩
end w675311.B.w027281

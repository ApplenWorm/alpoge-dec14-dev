import P.M55112

set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace w047994

def w293067 (N : ℕ) : v460876 g ℤ →+* v460876 g (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix

theorem w343131 {N : ℕ} {A B : v460876 g ℤ} : w217070 N A B ↔ w293067 N A = w293067 N B := by
  constructor
  · intro h; ext i j
    have := h i j
    rw [Matrix.sub_apply] at this
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).2 this).symm
  · intro h i j
    rw [Matrix.sub_apply]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).1 (congrFun (congrFun h i) j).symm

theorem w696348 (N : ℕ) (A : v460876 g ℤ) : w217070 N A A := w343131.2 rfl
theorem w828437 {N : ℕ} {A B : v460876 g ℤ} (h : w217070 N A B) : w217070 N B A := w343131.2 (w343131.1 h).symm
theorem w944662 {N : ℕ} {A B C : v460876 g ℤ} (h : w217070 N A B) (h' : w217070 N B C) : w217070 N A C :=
  w343131.2 ((w343131.1 h).trans (w343131.1 h'))
theorem w628060 {N N' : ℕ} {A B : v460876 g ℤ} (d : N ∣ N') (h : w217070 N' A B) : w217070 N A B :=
  fun i j => (Int.natCast_dvd_natCast.2 d).trans (h i j)
theorem w904567 {N : ℕ} {A B C D : v460876 g ℤ} (h : w217070 N A B) (h' : w217070 N C D) : w217070 N (A * C) (B * D) := by
  rw [w343131] at *; rw [map_mul, map_mul, h, h']

theorem w231131 (A B : v460876 g ℤ) : v886128 (A * B) = v886128 A * v886128 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem w545080 : v886128 (1 : v460876 g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem w347149 (A : v460876 g ℤ) : v886128 (-A) = -v886128 A := by ext i j; simp [v886128]
theorem w842521 (γ : w467740 g) : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
theorem w069599 (γ : w467740 g) : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
theorem w973586 (γ : w467740 g) : (v886128 γ.1)⁻¹ = v886128 (γ⁻¹).1 :=
  Matrix.inv_eq_right_inv (by rw [← w231131, w842521, w545080])

section
variable (h2 : v972529)
include h2
theorem w411693 (γ : v460876 g ℤ) : v089970 γ = w913766 (v886128 γ) := funext fun τ => (h2 g).1 γ τ
theorem w893910 (γ : w467740 g) {τ : w300491 g} (h : τ ∈ w499241 g) : v089970 γ.1 τ ∈ w499241 g := by
  rw [w411693 h2]; exact (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).1
theorem w963817 (δ γ : w467740 g) {τ : w300491 g} (h : τ ∈ w499241 g) : v089970 (δ * γ).1 τ = v089970 δ.1 (v089970 γ.1 τ) := by
  simp only [w411693 h2]
  have : v886128 (δ * γ).1 = v886128 δ.1 * v886128 γ.1 := w231131 _ _
  rw [this]
  exact (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).2.2 _ ((h2 g).2.1 δ).1
theorem v834731 (τ : w300491 g) : v089970 (1 : w467740 g).1 τ = τ := by
  rw [w411693 h2]
  have : v886128 (1 : w467740 g).1 = 1 := w545080
  rw [this]; exact ((h2 g).2.2.1 τ).1
theorem w107979 (γ : w467740 g) {τ : w300491 g} (h : τ ∈ w499241 g) : v089970 (γ⁻¹).1 (v089970 γ.1 τ) = τ := by
  rw [← w963817 h2 _ _ h, inv_mul_cancel, v834731 h2]
theorem w303234 (γ : w467740 g) {τ : w300491 g} (h : τ ∈ w499241 g) : v089970 γ.1 (v089970 (γ⁻¹).1 τ) = τ := by
  rw [← w963817 h2 _ _ h, mul_inv_cancel, v834731 h2]
theorem w739925 {K : ℕ} (ε : w467740 g) (h : w217070 K ε.1 1 ∨ w217070 K ε.1 (-1)) :
    ∃ ε' : w467740 g, w217070 K ε'.1 1 ∧ ∀ τ ∈ w499241 g, v089970 ε'.1 τ = v089970 ε.1 τ := by
  rcases h with h | h
  · exact ⟨ε, h, fun _ _ => rfl⟩
  · let m : w467740 g := ⟨-1, SymplecticGroup.neg_mem (Submonoid.one_mem _)⟩
    refine ⟨m * ε, ?_, fun τ hτ => ?_⟩
    · have := w904567 (w696348 K (-1 : v460876 g ℤ)) h
      rw [neg_mul_neg, one_mul] at this
      exact this
    · rw [w963817 h2 _ _ hτ, w411693 h2 m.1]
      have : v886128 m.1 = -1 := by rw [← w545080, ← w347149]
      rw [this]; exact ((h2 g).2.2.1 _).2
theorem w325085 (δ γ : w467740 g) {X : Set (w300491 g)} (h : X ⊆ w499241 g) :
    v089970 (δ * γ).1 '' X = v089970 δ.1 '' (v089970 γ.1 '' X) := by
  rw [Set.image_image]; exact Set.image_congr fun τ hτ => w963817 h2 _ _ (h hτ)
theorem w976531 (X : Set (w300491 g)) : v089970 (1 : w467740 g).1 '' X = X := by
  rw [Set.image_congr fun τ _ => v834731 h2 τ, Set.image_id']
theorem w590365 (γ : w467740 g) {X : Set (w300491 g)} (h : X ⊆ w499241 g) : v089970 γ.1 '' X ⊆ w499241 g := by
  rintro _ ⟨τ, hτ, rfl⟩; exact w893910 h2 γ (h hτ)
theorem w758089 {γ : w467740 g} {X Y : Set (w300491 g)} (h : X ⊆ w499241 g) (e : v089970 γ.1 '' X = Y) :
    v089970 (γ⁻¹).1 '' Y = X := by
  rw [← e, ← w325085 h2 _ _ h, inv_mul_cancel, w976531 h2]
theorem w828154 (Γ : Subgroup (w467740 g)) (X : Set (w300491 g)) : X ⊆ w059429 Γ X :=
  fun τ h => ⟨1, Γ.one_mem, τ, h, (v834731 h2 τ).symm⟩
theorem w471515 {Γ : Subgroup (w467740 g)} {γ : w467740 g} (hγ : γ ∈ Γ) {X : Set (w300491 g)} (h : X ⊆ w499241 g) :
    w059429 Γ (v089970 γ.1 '' X) = w059429 Γ X := by
  ext τ; constructor
  · rintro ⟨δ, hδ, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨δ * γ, Γ.mul_mem hδ hγ, y, hy, (w963817 h2 _ _ (h hy)).symm⟩
  · rintro ⟨δ, hδ, y, hy, rfl⟩
    refine ⟨δ * γ⁻¹, Γ.mul_mem hδ (Γ.inv_mem hγ), _, ⟨y, hy, rfl⟩, ?_⟩
    rw [← w963817 h2 _ _ (h hy), inv_mul_cancel_right]
theorem w896693 (Γ : Subgroup (w467740 g)) (hΓ : Γ.FiniteIndex) {X : Set (w300491 g)} (h : X ⊆ w499241 g) :
    {Z | ∃ γ : w467740 g, Z = w059429 Γ (v089970 γ.1 '' X)}.Finite := by
  refine (Set.finite_range fun q : w467740 g ⧸ Γ => w059429 Γ (v089970 (q.out⁻¹).1 '' X)).subset ?_
  rintro _ ⟨γ, rfl⟩
  obtain ⟨δ, hδ⟩ := QuotientGroup.mk_out_eq_mul Γ γ⁻¹
  refine ⟨QuotientGroup.mk γ⁻¹, ?_⟩
  simp only [hδ, _root_.mul_inv_rev, inv_inv]
  rw [w325085 h2 _ _ h, w471515 h2 (Γ.inv_mem δ.2) (w590365 h2 γ h)]
theorem move (h12 : w997614) (γ : w467740 g) (𝔩 : Lie g) : ∃ w431854 : Lie g, w773707 (v886128 γ.1) 𝔩 w431854 ∧
    Module.finrank ℚ w431854 = Module.finrank ℚ 𝔩 ∧ ∀ τ ∈ w499241 g, (w496948 𝔩 τ → w496948 w431854 (v089970 γ.1 τ)) ∧
      (v970510 𝔩 τ → v970510 w431854 (v089970 γ.1 τ)) ∧ v089970 γ.1 '' v460018 𝔩 τ = v460018 w431854 (v089970 γ.1 τ) ∧
      w457948 w431854 (v089970 γ.1 τ) = w457948 𝔩 τ := by
  obtain ⟨a, -, c⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨w431854, h⟩ := a 𝔩
  obtain ⟨c1, -, w915672⟩ := c 𝔩 w431854 h
  refine ⟨w431854, h, c1, fun τ hτ => ?_⟩
  rw [w411693 h2]
  exact ⟨(w915672 τ hτ).1, (w915672 τ hτ).2.1, (w915672 τ hτ).2.2.2⟩
end

theorem w253176 (Γ : Subgroup (w467740 g)) {X Y : Set (w300491 g)} (h : X ⊆ Y) : w059429 Γ X ⊆ w059429 Γ Y := by
  rintro _ ⟨γ, hγ, y, hy, rfl⟩; exact ⟨γ, hγ, y, h hy, rfl⟩
theorem w343154 (𝔩 : Lie g) (τ : w300491 g) : v460018 𝔩 τ ⊆ w499241 g := fun _ h => h.1

theorem w813195 (h4 : w347176) {ρ : ℂ ≃+* ℂ} {a b : w300491 g} {u : ℕ → v460876 g ℤ} (m : w180751 ρ a b u) (δ : w467740 g)
    (h : w217070 4 δ.1 1 ∨ w217070 4 δ.1 (-1)) : w180751 ρ a (v089970 δ.1 b) fun N => δ.1 * u N :=
  (h4 g).1 ρ (RingEquiv.refl ℂ) a b _ u _ m ((h4 g).2 δ b m.tgt h)
theorem w979675 (h4 : w347176) {ρ : ℂ ≃+* ℂ} {a b : w300491 g} {u : ℕ → v460876 g ℤ} (ha : a ∈ w499241 g) (δ : w467740 g)
    (h : w217070 4 δ.1 1 ∨ w217070 4 δ.1 (-1)) (m : w180751 ρ (v089970 δ.1 a) b u) : w180751 ρ a b fun N => u N * δ.1 :=
  (h4 g).1 (RingEquiv.refl ℂ) ρ a _ b _ u ((h4 g).2 δ a ha h) m
theorem w142210 {ρ : ℂ ≃+* ℂ} {a b x y : w300491 g} {u : ℕ → v460876 g ℤ} (m : w180751 ρ a b u) {N N' : ℕ} (h0 : 0 < N')
    (d : N ∣ N') (h : w202300 ρ u N' x y) : w202300 ρ u N x y := by
  obtain ⟨v, mv, c⟩ := h
  exact ⟨v, mv, w944662 (mv.w555095 N N' h0 d) (w944662 (w628060 d c) (w828437 (m.w555095 N N' h0 d)))⟩
theorem w198953 {ρ : ℂ ≃+* ℂ} {a b : w300491 g} {u : ℕ → v460876 g ℤ} (m : w180751 ρ a b u) (N : ℕ) : w202300 ρ u N a b :=
  ⟨u, m, w696348 _ _⟩

theorem w614713 {M : ℕ} {𝒯 : Finset (Finset (w529675 g M))} (l : w816164 g M 𝒯) {γ : w467740 g} (h : γ ∈ w006465 g M) :
    w217070 (2 * M) γ.1 1 ∨ w217070 (2 * M) γ.1 (-1) := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, b⟩ := l
  exact b.w602365 γ h
theorem w965441 {M : ℕ} {𝒯 : Finset (Finset (w529675 g M))} (l : w816164 g M 𝒯) {γ : w467740 g} (h : γ ∈ w006465 g M) :
    w217070 4 γ.1 1 ∨ w217070 4 γ.1 (-1) :=
  (w614713 l h).imp (w628060 (l.2.1.mul_left 2)) (w628060 (l.2.1.mul_left 2))

theorem w913018 {α : Type} {𝒳 : Set α} (f : 𝒳.Finite) (P : α → ℕ → Prop)
    (hP : ∀ Y n n', 0 < n' → n ∣ n' → P Y n' → P Y n) (h : ∀ n, 0 < n → ∃ Y ∈ 𝒳, P Y n) :
    ∃ Y ∈ 𝒳, ∀ n, 0 < n → P Y n := by
  by_contra hc
  have : ∀ Y, ∃ n, 0 < n ∧ (Y ∈ 𝒳 → ¬ P Y n) := fun Y => by
    by_contra h'
    push Not at h'
    exact hc ⟨Y, (h' 1 one_pos).1, fun n hn => (h' n hn).2⟩
  choose n hn using this
  have hp : 0 < ∏ Y ∈ f.toFinset, n Y := Finset.prod_pos fun Y _ => (hn Y).1
  obtain ⟨Y, hY, w768970⟩ := h _ hp
  exact (hn Y).2 hY (hP Y _ _ hp (Finset.dvd_prod_of_mem n (f.mem_toFinset.2 hY)) w768970)

theorem w524305 (M : ℕ) : (fun _ => 1 : w300491 g → ℂ) ∈ w500648 M :=
  ⟨0, 1, isHomogeneous_one _ _, fun _ => trivial, by simp⟩
theorem w336665 {M : ℕ} {f f' : w300491 g → ℂ} (h : f ∈ w500648 M) (h' : f' ∈ w500648 M) :
    (fun τ => f τ * f' τ) ∈ w500648 M := by
  obtain ⟨k, P, hP, -, rfl⟩ := h
  obtain ⟨k', P', hP', -, rfl⟩ := h'
  exact ⟨k + k', P * P', hP.mul hP', fun _ => trivial, by simp⟩
theorem w632317 {𝓕 : Set (w300491 g → ℂ)} {f : w300491 g → ℂ} (h : f ∈ 𝓕) : v556251 𝓕 {τ ∈ w499241 g | f τ = 0} :=
  ⟨{f}, Set.singleton_subset_iff.2 h, by simp⟩
theorem w877770 {𝓕 : Set (w300491 g → ℂ)} {W : Set (w300491 g)} (h : v556251 𝓕 W) : W ⊆ w499241 g := by
  obtain ⟨T, -, rfl⟩ := h; exact fun _ h => h.1

theorem w534039 {M : ℕ} {B : Set (w300491 g)} (hB : B ⊆ w499241 g) (ne : B.Nonempty)
    (w403806 : ∀ f ∈ w500648 M, ∀ f' ∈ w500648 M, (∀ τ ∈ B, f τ * f' τ = 0) →
      (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0) {𝒞 : Set (Set (w300491 g))} (fin : 𝒞.Finite)
    (cl : ∀ Y ∈ 𝒞, v556251 (w500648 M) Y) (w511153 : B ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, B ⊆ Y := by
  by_contra hc
  have hc' : ∀ Y ∈ 𝒞, ¬ B ⊆ Y := fun Y hY h => hc ⟨Y, hY, h⟩
  have key : ∃ f ∈ w500648 M, (∀ Y ∈ 𝒞, ∀ τ ∈ Y, f τ = 0) ∧ ¬ ∀ τ ∈ B, f τ = 0 := by
    clear w511153 hc
    induction 𝒞, fin using Set.Finite.induction_on with
    | empty => exact ⟨_, w524305 M, by simp, fun h => one_ne_zero (h _ ne.some_mem)⟩
    | @insert Y s _ _ ih =>
      obtain ⟨f, hf, w085608, f1⟩ := ih (fun Z w512847 => cl Z (Set.mem_insert_of_mem _ w512847))
        (fun Z w512847 => hc' Z (Set.mem_insert_of_mem _ w512847))
      obtain ⟨T, hT, e⟩ := cl Y (Set.mem_insert _ _)
      have : ∃ f' ∈ T, ¬ ∀ τ ∈ B, f' τ = 0 := by
        by_contra h
        push Not at h
        exact hc' Y (Set.mem_insert _ _) fun τ hτ => e ▸ ⟨hB hτ, fun f' hf' => h f' hf' τ hτ⟩
      obtain ⟨f', hf', f2⟩ := this
      refine ⟨_, w336665 hf (hT hf'), ?_, fun h => (w403806 f hf f' (hT hf') h).elim f1 f2⟩
      rintro Z (rfl | w512847) τ hτ
      · rw [e] at hτ; simp [hτ.2 f' hf']
      · simp [w085608 Z w512847 τ hτ]
  obtain ⟨f, -, w085608, f1⟩ := key
  exact f1 fun τ hτ => let ⟨Y, hY, h⟩ := w511153 hτ; w085608 Y hY τ h

end w047994
end w810138

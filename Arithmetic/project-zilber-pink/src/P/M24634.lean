import P.M00794

set_option autoImplicit false
noncomputable section
namespace w174642.w644558
open Matrix Complex v805736 Finset w174642.B w174642.w990842
open w810138 (w300491 v460876 w467740 Lie w613553 v089970 den w408147 v232593 w499241 w040329 toR v886128 w668408 w457948 w398963 v034485 w238469 v804937 v972529 w556393 w129794 w973823 w753698 w800264 w814766 w496948 v460018)
open w581521 (w148367 ad w825663 w715738 v202846 w293545 w196953 w012146 w323984 v724242)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : w148367 n} {J₀ : Fin n → ℝ} (c : v748001 L J₀ g m) (h₀ : J₀ ∈ w715738 L)

theorem w266337 (l1 : v804937) {𝔨 : Lie g} {τ : w300491 g} (h : τ ∈ w499241 g) : τ ∈ v232593 𝔨 ↔ w040329 τ ∈ w398963 𝔨 :=
  ⟨fun ⟨_, _, a, b⟩ => (((l1 g).1 τ h).2.2.2.2 _).1 b ▸ a, fun a => ⟨h, _, a, (((l1 g).1 τ h).2.2.2.2 _).2 rfl⟩⟩

abbrev v657442 (U : Submodule ℚ (Fin n → ℚ)) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))

theorem w200560 (X : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℚ) :
    (fun i => ((X.map (Int.cast : ℤ → ℚ) *ᵥ x) i : ℝ)) = X.map (Int.cast : ℤ → ℝ) *ᵥ fun i => (x i : ℝ) :=
  funext fun i => by simp [mulVec, dotProduct]

include h₀
theorem v233583 {𝔨 : Lie g} {U : Submodule ℚ (Fin n → ℚ)} (h1 : ∀ A ∈ 𝔨, ∃ x ∈ U, ∃ w, A = w258383 ℚ c x + w982633 ℚ c w)
    (h2 : ∀ x ∈ U, ∃ w, w258383 ℚ c x + w982633 ℚ c w ∈ 𝔨) (x : Fin n → ℝ) : x ∈ v657442 U ↔ ∃ w, w258383 ℝ c x + w982633 ℝ c w ∈ w398963 𝔨 := by
  refine ⟨fun h => ?_, fun ⟨w, h⟩ => ?_⟩
  · have : v657442 U ≤ (w398963 𝔨 ⊔ (w982633 ℝ c).range).comap (w258383 ℝ c) := Submodule.span_le.2 (by
      rintro _ ⟨x, a, rfl⟩
      obtain ⟨w, b⟩ := h2 x a
      refine Submodule.mem_sup.2 ⟨toR _, Submodule.subset_span ⟨_, b, rfl⟩, _, ⟨-fun i => (w i : ℝ), rfl⟩, ?_⟩
      rw [w083930, w030402, w922917, map_neg, add_neg_cancel_right])
    obtain ⟨A, a, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 (this h)
    exact ⟨-w, by rwa [← e, map_neg, add_neg_cancel_right]⟩
  · have : w398963 𝔨 ≤ (v657442 U).map (w258383 ℝ c) ⊔ (w982633 ℝ c).range := Submodule.span_le.2 (by
      rintro _ ⟨A, a, rfl⟩
      obtain ⟨x, b, w, rfl⟩ := h1 A a
      exact Submodule.mem_sup.2 ⟨_, ⟨_, Submodule.subset_span ⟨x, b, rfl⟩, (w030402 c x).symm⟩, _, ⟨_, (w922917 c w).symm⟩,
        (w083930 _ _).symm⟩)
    obtain ⟨_, ⟨y, b, rfl⟩, _, ⟨w', rfl⟩, e⟩ := Submodule.mem_sup.1 (this h)
    exact w845838 c h₀ (w384556 c w') (w384556 c w) e ▸ b

theorem w029236 (l1 : v804937) (p : w188430) {𝔨 : Lie g} {U : Submodule ℚ (Fin n → ℚ)}
    (k : ∀ x, x ∈ v657442 U ↔ ∃ w, w258383 ℝ c x + w982633 ℝ c w ∈ w398963 𝔨) {τ : w300491 g} {x : Fin n → ℝ} (o : c.w878349 τ x)
    (b : ∀ w, w258383 ℝ c x + w982633 ℝ c w ∈ w398963 𝔨 → τ ∈ v232593 𝔨) : τ ∈ v232593 𝔨 ↔ x ∈ w581521.v232593 L J₀ U := by
  refine ⟨fun h => ⟨w309647 p h₀ o, ((v657442 U).smul_mem_iff (two_ne_zero (α := ℝ))).1 ((k _).2 ⟨c.t, ?_⟩)⟩,
    fun h => ((k x).1 h.2).elim b⟩
  rw [map_smul, ← w290572, ← o.2]
  exact (w266337 l1 h.1).1 h

theorem w169120 {R : Type} [Field R] [CharZero R] (M : Matrix (Fin n) (Fin n) R) :
    ∃ Φ : v460876 g R →ₗ[R] v460876 g R, ∀ x w, Φ (w258383 R c x + w982633 R c w) = w258383 R c (M *ᵥ x) + w982633 R c w := by
  obtain ⟨π, hπ⟩ := w653808 (R := R) c h₀
  refine ⟨LinearMap.id + w258383 R c ∘ₗ (M - 1).mulVecLin ∘ₗ π, fun x w => ?_⟩
  rw [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, LinearMap.comp_apply, hπ, mulVecLin_apply,
    sub_mulVec, one_mulVec, map_sub]
  abel

theorem v905798 (γ : GL (Fin n) ℤ) (h : w323984 L J₀ γ) : ∃ (φ : c.v674267 ≃ₗ⁅ℚ⁆ c.v674267) (ψ : v460876 g ℝ →ₗ[ℝ] v460876 g ℝ),
    (∀ A : c.v674267, ψ (toR A.1) = toR (φ A).1) ∧ ∀ x, c.v463679 (w581521.v089970 γ x) = ψ (c.v463679 x) := by
  choose Φ hΦ using w169120 (R := ℚ) c h₀
  obtain ⟨ψ, hψ⟩ := w169120 c h₀ (w656176 ℝ γ)
  have mem : ∀ M (A : c.v674267), Φ M A.1 ∈ c.v674267 := fun M A => by
    obtain ⟨x, w, e⟩ := (w512826 c _).1 A.2
    exact (w512826 c _).2 ⟨M *ᵥ x, w, by rw [e, hΦ]⟩
  have w136914 : ∀ M M', M * M' = 1 → ∀ A : c.v674267, Φ M (Φ M' A.1) = A.1 := fun M M' i A => by
    obtain ⟨x, w, e⟩ := (w512826 c _).1 A.2
    rw [e, hΦ, hΦ, mulVec_mulVec, i, one_mulVec]
  have li : ∀ A B : c.v674267, Φ (w656176 ℚ γ) (A.1 * B.1 - B.1 * A.1) =
      Φ (w656176 ℚ γ) A.1 * Φ (w656176 ℚ γ) B.1 - Φ (w656176 ℚ γ) B.1 * Φ (w656176 ℚ γ) A.1 := fun A B => by
    obtain ⟨x, w, e⟩ := (w512826 c _).1 A.2
    obtain ⟨y, w', e'⟩ := (w512826 c _).1 B.2
    have := hΦ (w656176 ℚ γ) (ad L ℚ x *ᵥ y) 0
    rw [map_zero, add_zero, add_zero] at this
    rw [e, e', w139012, this, hΦ, hΦ, w139012, mulVec_mulVec, mulVec_mulVec, w787498 h]
  refine ⟨{ toFun := fun A => ⟨_, mem (w656176 ℚ γ) A⟩
            map_add' := fun A B => Subtype.ext (map_add (Φ _) A.1 B.1)
            map_smul' := fun r A => Subtype.ext (map_smul (Φ _) r A.1)
            map_lie' := fun {A B} => Subtype.ext (li A B)
            invFun := fun A => ⟨_, mem (w656176 ℚ γ⁻¹) A⟩
            left_inv := fun A => Subtype.ext (w136914 _ _ (w619373 γ).2 A)
            right_inv := fun A => Subtype.ext (w136914 _ _ (w619373 γ).1 A) }, ψ, fun A => ?_, fun x => ?_⟩
  · obtain ⟨x, w, e⟩ := (w512826 c _).1 A.2
    change _ = toR (Φ (w656176 ℚ γ) A.1)
    rw [e, hΦ, w083930, w083930, w030402, w030402, w922917, hψ, w200560]
  · rw [w290572, w290572, ← map_smul (w258383 ℝ c) _ x, hψ, mulVec_smul, map_smul]
    rfl

omit h₀
theorem w152994 (l1 : v804937) (w166225 : w556393) (w285968 : w129794) (w811016 : w753698) (p : w188430) : w264206 := fun g n m L J₀ c h₀ => by
  refine ⟨fun U hU => ?_, fun 𝔨 le ⟨τ₁, h₁⟩ => ?_, v905798 c h₀⟩
  · let 𝔨 : Lie g := { U.map (w258383 ℚ c) ⊔ (w982633 ℚ c).range with
      lie_mem' := fun {A B} a b => by
        obtain ⟨_, ⟨x, a', rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 a
        obtain ⟨_, ⟨y, b', rfl⟩, _, ⟨w', rfl⟩, rfl⟩ := Submodule.mem_sup.1 b
        exact Submodule.mem_sup_left (S := U.map (w258383 ℚ c)) ⟨_, hU x a' y b', (w139012 c x y w w').symm⟩ }
    have h1 : ∀ A ∈ 𝔨, ∃ x ∈ U, ∃ w, A = w258383 ℚ c x + w982633 ℚ c w := fun A a => by
      obtain ⟨_, ⟨x, a', rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 a
      exact ⟨x, a', w, rfl⟩
    have h2 : ∀ x ∈ U, ∀ w, w258383 ℚ c x + w982633 ℚ c w ∈ 𝔨 := fun x a w => Submodule.mem_sup.2 ⟨_, ⟨x, a, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
    have h3 : ∀ w, w982633 ℝ c w ∈ w398963 𝔨 := w170761 𝔨 c.z fun i => by
      have := h2 0 U.zero_mem (Pi.single i 1)
      rwa [map_zero, zero_add, w982633, Fintype.linearCombination_apply_single, one_smul] at this
    refine ⟨𝔨, fun A a => (w512826 c A).2 (let ⟨x, _, h⟩ := h1 A a; ⟨x, h⟩), fun τ x o =>
      w029236 c h₀ l1 p (v233583 c h₀ h1 fun x a => ⟨0, h2 x a 0⟩) o fun w b => (w266337 l1 o.1.1).2 ?_⟩
    rw [o.2]
    exact add_mem (Submodule.smul_mem _ _ (((w398963 𝔨).add_mem_iff_left (h3 w)).1 b)) (h3 c.t)
  · let U := (𝔨.toSubmodule ⊔ (w982633 ℚ c).range).comap (w258383 ℚ c)
    have h2 : ∀ x, x ∈ U ↔ ∃ w, w258383 ℚ c x + w982633 ℚ c w ∈ 𝔨 := fun x => ⟨fun h => by
      obtain ⟨A, a, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 h
      exact ⟨-w, by rwa [← e, map_neg, add_neg_cancel_right]⟩, fun ⟨w, h⟩ =>
        Submodule.mem_sup.2 ⟨_, h, _, ⟨-w, rfl⟩, by rw [map_neg, add_neg_cancel_right]⟩⟩
    have sp : w810138.w522554 𝔨 := fun A a => w771417 c w285968 A (le a)
    refine ⟨U, fun x a y b => ?_, fun τ x o => w029236 c h₀ l1 p (v233583 c h₀ (fun A a => ?_) fun x => (h2 x).1) o fun w b =>
      (((w811016 g τ₁).2.1 𝔨 ⟨h₁.1, sp, (w266337 l1 h₁.1).1 h₁⟩).2.2.1 τ).2 ⟨o.1.1, sp, fun A a => ?_⟩⟩
    · obtain ⟨w, a⟩ := (h2 x).1 a
      obtain ⟨w', b⟩ := (h2 y).1 b
      exact (h2 _).2 ⟨0, by rw [map_zero, add_zero, ← w139012 c x y w w']; exact 𝔨.lie_mem a b⟩
    · obtain ⟨x, w, e⟩ := (w512826 c A).1 (le a)
      exact ⟨x, (h2 x).2 ⟨w, e ▸ a⟩, w, e⟩
    · have a' : toR A ∈ w398963 𝔨 := Submodule.subset_span ⟨A, a, rfl⟩
      obtain ⟨y, w', rfl⟩ := (w512826 c A).1 (le a)
      rw [w083930, w030402, w922917] at a' ⊢
      rw [o.2, w436422, ← w139012 c x _ w fun i => (w' i : ℝ)]
      exact Submodule.smul_mem _ _ (((w166225 g).2.2 𝔨).2.2.1 _ b _ a')

end w174642.w644558

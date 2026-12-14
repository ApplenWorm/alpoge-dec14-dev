import P.M64158
set_option autoImplicit false
noncomputable section
namespace v805736.w310641
open Matrix w810138
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev ψ : v460876 g ℚ →+* v460876 g ℝ := (Rat.castHom ℝ).mapMatrix
theorem w149471 : Function.Injective (ψ (g := g)) := Matrix.map_injective (Rat.cast_injective (α := ℝ))
theorem w780582 (q : ℚ) (a : v460876 g ℚ) : ψ (q • a) = q • ψ a := by ext i j; simp [Rat.smul_def]

theorem v905798 {𝔥 : Lie g} {u v : v460876 g ℝ} (u1 : u * v = 1) (h : w536022 𝔥 u) (h' : w536022 𝔥 v) :
    ∃ φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥, ∀ A : 𝔥, u * ψ A.1 * v = ψ (φ A).1 := by
  have w780697 := mul_eq_one_comm.1 u1
  choose B hB e using fun A : 𝔥 => h A.1 A.2
  have e' : ∀ A, ψ (B A) = u * ψ A.1 * v := fun A => by rw [show u * ψ A.1 = ψ (B A) * u from e A, mul_assoc, u1, mul_one]
  let f : 𝔥 →ₗ⁅ℚ⁆ 𝔥 :=
    { toFun := fun A => ⟨B A, hB A⟩
      map_add' := fun a b => Subtype.ext (w149471 (by
        change ψ (B (a + b)) = ψ (B a + B b)
        rw [map_add, e', e', e', ← add_mul, ← mul_add, ← map_add]; rfl))
      map_smul' := fun q a => Subtype.ext (w149471 (by
        change ψ (B (q • a)) = ψ (q • B a)
        rw [w780582, e', e', ← smul_mul_assoc, ← mul_smul_comm, ← w780582]; rfl))
      map_lie' := fun {a b} => Subtype.ext (w149471 (by
        change ψ (B ⁅a, b⁆) = ψ (B a * B b - B b * B a)
        rw [e', show (⁅a, b⁆ : 𝔥).1 = a.1 * b.1 - b.1 * a.1 from rfl, map_sub, map_sub, map_mul, map_mul, map_mul,
          map_mul, e', e']
        linear_combination (norm := noncomm_ring) u * ψ b.1 * w780697 * ψ a.1 * v - u * ψ a.1 * w780697 * ψ b.1 * v)) }
  refine ⟨LieEquiv.ofBijective f ⟨fun a b hab => Subtype.ext (w149471 ?_), fun a => ?_⟩, fun A => (e' A).symm⟩
  · have : u * ψ a.1 * v = u * ψ b.1 * v := (e' a).symm.trans ((congrArg (fun x : 𝔥 => ψ x.1) hab).trans (e' b))
    linear_combination (norm := noncomm_ring) v * this * u - w780697 * (ψ a.1 - ψ b.1) * (v * u) - (ψ a.1 - ψ b.1) * w780697
  · obtain ⟨b, hb, e⟩ := h' a.1 a.2
    refine ⟨⟨b, hb⟩, Subtype.ext (w149471 ((e' _).trans ?_))⟩
    rw [mul_assoc, ← show v * ψ a.1 = ψ b * v from e, ← mul_assoc, u1, one_mul]

theorem w765667 (l1 : v804937) : w739289 := by
  classical
  rintro act w734766 g 𝔥 Γ w217862 w713276 hn ⟨F, hF⟩ ⟨N₀, w314287, hN⟩
  obtain ⟨a1, a2, a3, w560602⟩ := act g
  have w137440 : ∀ τ ∈ w499241 g, ∀ A, w408147 τ A ↔ A = w040329 τ := fun τ hτ => ((l1 g).1 τ hτ).2.2.2.2
  have m768693 : ∀ u : Γ, u.1.1 * u⁻¹.1.1 = 1 := fun u => congrArg (fun x : Γ => x.1.1) (mul_inv_cancel u)
  have rat : ∀ u : Γ, ∃ (φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥) (θ : v460876 g ℝ →ₗ[ℝ] v460876 g ℝ), (∀ A : 𝔥, θ (ψ A.1) = ψ (φ A).1) ∧
      ∀ τ ∈ v232593 𝔥, ∀ Y, w408147 τ Y → w408147 (w399316 u.1.1 τ) (θ Y) := fun u => by
    obtain ⟨φ, hφ⟩ := v905798 (m768693 u) (hn _ u.2) (hn _ u⁻¹.2)
    refine ⟨φ, LinearMap.mulLeftRight ℝ (u.1.1, u⁻¹.1.1), hφ, fun τ hτ Y hY => ?_⟩
    obtain ⟨w747348, w583709, -⟩ := (w560602 _ u.1.2).2.2 τ hτ.1
    rw [w137440 _ w747348, w583709, (w137440 τ hτ.1 Y).1 hY, inv_eq_right_inv (m768693 u)]
    rfl
  let ι : w467740 g →* symplecticGroup (Fin g) ℝ := MonoidHom.mk' (fun δ => ⟨w041377 δ, a2 δ⟩) fun _ _ =>
    Subtype.ext (Matrix.map_mul (f := Int.castRingHom ℝ))
  let H : Subgroup Γ := ι.range.comap Γ.subtype
  have hH : ∀ (u : Γ) (δ : w467740 g), u.1.1 = w041377 δ → u ∈ H := fun u δ e => ⟨δ, Subtype.ext e.symm⟩
  have rep : ∀ (u : Γ) (δ : w467740 g), u.1.1 = w041377 δ →
      v208099 𝔥 (fun u : Γ => w399316 u.1.1) (fun u τ => (w955545 u.1.1 τ).det) 1 u δ := fun u δ e τ _ => by
    dsimp only
    rw [e, (a1 δ τ).1, (a1 δ τ).2, pow_one]
    exact ⟨rfl, rfl⟩
  haveI : Finite (Γ ⧸ H) := Finite.of_surjective (fun v : F => ((v.1⁻¹ : Γ) : Γ ⧸ H)) fun q => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨v, w573381, δ, e⟩ := hF u⁻¹
    exact ⟨⟨v, w573381⟩, (QuotientGroup.eq.2 (hH _ δ e)).symm⟩
  haveI : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨τ₀, t1, Y, t2, w823203⟩ := id w713276
  choose n n0 hc using fun v : Γ => w734766 g 𝔥 τ₀ ⟨t1, w217862, (w137440 τ₀ t1 Y).1 w823203 ▸ t2⟩ v.1.1 v.1.2 (hn _ v.2)
  refine ⟨w217862, w713276, one_pos, fun τ hτ => ⟨a3 τ, fun γ => ⟨⟨((w560602 _ γ.1.2).2.2 τ hτ.1).1, ?_⟩, fun δ => ?_⟩⟩,
    fun γ => ⟨(w560602 _ γ.1.2).1.mono fun _ h => h.1, fun p q => ((w560602 _ γ.1.2).2.1 p q).mono fun _ h => h.1⟩, rat,
    fun γ τ hτ => ?_, H.normalCore, N₀ * ∏ v ∈ F, n v, inferInstance, inferInstance,
    mul_pos w314287 (Finset.prod_pos fun v _ => n0 v), fun γ hγ => ?_, fun δ hδ w227763 => ?_⟩
  · obtain ⟨φ, θ, h1, h2⟩ := rat γ
    obtain ⟨Y, w223984, y2⟩ := hτ.2
    refine ⟨θ Y, (Submodule.span_le (p := (w398963 𝔥).comap θ)).2 ?_ w223984, h2 τ hτ Y y2⟩
    rintro _ ⟨A, hA, rfl⟩
    exact Submodule.subset_span ⟨_, (φ ⟨A, hA⟩).2, (h1 ⟨A, hA⟩).symm⟩
  · obtain ⟨w747348, w583709⟩ := ((w560602 _ γ.1.2).2.2 τ hτ.1).2.2.2 _ δ.1.2
    exact ⟨w747348, (congrArg det w583709).trans (det_mul _ _)⟩
  · rw [pow_one, pow_one]
    exact ((w560602 _ γ.1.2).2.2 τ hτ.1).2.2.1
  · obtain ⟨δ, e⟩ := H.normalCore_le hγ
    exact ⟨δ, rep γ δ (congrArg Subtype.val e).symm⟩
  · obtain ⟨γ, e⟩ := hN δ (fun p q => (Int.natCast_dvd_natCast.2 (dvd_mul_right _ _)).trans (hδ p q)) w227763
    refine ⟨γ, fun b => ?_, rep γ δ e⟩
    obtain ⟨v, w573381, ε, e1⟩ := hF b
    obtain ⟨δ', e2⟩ := hc v δ (fun p q => (Int.natCast_dvd_natCast.2
      ((Finset.dvd_prod_of_mem n w573381).mul_left _)).trans (hδ p q)) w227763
    have m1 := hH _ ε e1
    have w066881 := hH (v * γ * v⁻¹) δ' (by
      change v.1.1 * γ.1.1 * v⁻¹.1.1 = _
      rw [show γ.1.1 = w041377 δ from e, e2, mul_assoc, m768693, mul_one])
    convert H.mul_mem (H.mul_mem m1 w066881) (H.inv_mem m1) using 1
    group
end v805736.w310641

module
public import P.M11396

public section

namespace w439130.w611278.w141474

open w439130.v587466 TensorProduct v160468

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : w558219 R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]

private theorem w451074 {ι : Type} (y : ι → K) (m : ℕ) :
    w189907 B y m ≤ Submodule.span B (Set.range fun γ : Fin m → ι => w383236 y γ) := by
  induction m with
  | zero =>
    rw [w189907, pow_zero, Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨Fin.elim0, by simp [w383236]⟩
  | succ m ih =>
    rw [w189907, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.snoc β a, by simp [w383236, Fin.prod_univ_castSucc]⟩

private theorem w254612 {ι : Type} (y : ι → K) (m : ℕ) (p : w189907 B y m) :
    p ∈ Submodule.span B (Set.range fun γ : Fin m → ι =>
      (⟨w383236 y γ, w378628 B y γ⟩ : w189907 B y m)) := by
  have key := w451074 y m p.2
  rw [show (Set.range fun γ : Fin m → ι => w383236 y γ) = (w189907 B y m).subtype ''
    Set.range fun γ : Fin m → ι => (⟨w383236 y γ, w378628 B y γ⟩ : w189907 B y m)
    by rw [← Set.range_comp]; rfl, ← Submodule.map_span] at key
  obtain ⟨q, hq, hqp⟩ := key
  rwa [← Subtype.ext hqp]

omit [Algebra R B] in
private theorem w748451 {𝒟 : w857924 F B T} (φ : 𝒟.w556910 𝒟) (r : T)
    (z : T ⊗[B] w208618 B F.coord) : φ.onFun (r • z) = φ.w830426 r • φ.onFun z := by
  rw [Algebra.smul_def, map_mul, φ.w333324, ← Algebra.smul_def]

omit [Algebra R B] in
private theorem w046591 {𝒟 : w857924 F B T} {t : Tˣ} {φ : 𝒟.w556910 𝒟}
    (hφ : w067123 t φ) (a : F.w069212) :
    φ.onFun (w191057 F B T a) = w191057 F B T a := by
  have h := hφ.1 0 1 (w475831 B F.w867504 F.origin a)
    (by simp [w475831, map_div₀, F.w262637])
  simpa [w191057, w270602] using h

private theorem w088099 [IsScalarTower R B K] {𝒟 : w857924 F B T} {t : Tˣ}
    {φ : 𝒟.w556910 𝒟} (hφ : w067123 t φ)
    (hR : ∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      φ.w830426 (algebraMap B T (algebraMap R B r)) =
        (t : T) ^ d * algebraMap B T (algebraMap R B r))
    (π : w689945 F B) (l : F.w042895) (s : T ⊗[B] w189907 B F.coord (F.order + 2)) :
    ∃ s', φ.onFun (w811641 F B T _ s) = w811641 F B T _ s' ∧
      φ.w830426 (w811071 B T (π.form l) s) =
        (t : T) ^ F.w341637 * w811071 B T (π.form l) s' := by
  induction s using TensorProduct.inductionOn with
  | add s₁ s₂ h₁ h₂ =>
    obtain ⟨s₁', e₁, f₁⟩ := h₁
    obtain ⟨s₂', e₂, f₂⟩ := h₂
    exact ⟨s₁' + s₂', by rw [map_add, map_add, e₁, e₂, map_add],
      by rw [map_add, map_add, f₁, f₂, map_add, mul_add]⟩
  | tmul r p =>
    refine Submodule.span_induction (p := fun p _ => ∀ r : T, ∃ s',
      φ.onFun (w811641 F B T _ (r ⊗ₜ p)) = w811641 F B T _ s' ∧
      φ.w830426 (w811071 B T (π.form l) (r ⊗ₜ p)) =
        (t : T) ^ F.w341637 * w811071 B T (π.form l) s') ?_ ?_ ?_ ?_
      (w254612 F.coord _ p) r
    · rintro _ ⟨γ, rfl⟩ r
      refine ⟨φ.w830426 r ⊗ₜ ⟨w383236 F.coord γ, w378628 B F.coord γ⟩, ?_,
        ?_⟩
      · have h := hφ.1 0 r (w342159 B F.coord F.origin _
          ⟨w383236 F.coord γ, w378628 B F.coord γ⟩)
          (by simp [w342159, w383236, map_div₀, map_prod, F.w262637])
        simpa using h
      · simp only [w811071, LinearMap.comp_apply, LinearMap.baseChange_tmul,
          LinearEquiv.coe_coe, AlgebraTensorModule.rid_tmul, π.w581860, Algebra.smul_def,
          map_mul, hR _ _ (F.w120579 l γ)]
        ring
    · intro r
      exact ⟨0, by simp⟩
    · intro p q _ _ hp hq r
      obtain ⟨p', e₁, f₁⟩ := hp r
      obtain ⟨q', e₂, f₂⟩ := hq r
      exact ⟨p' + q', by rw [tmul_add, map_add, map_add, e₁, e₂, map_add],
        by rw [tmul_add, map_add, map_add, f₁, f₂, map_add, mul_add]⟩
    · intro b p _ hp r
      rw [← smul_tmul]
      exact hp _

private theorem w221824 {π : w689945 F B} {𝒟 : w857924 F B T} (hs : π.w141924 𝒟)
    (hg : w479461 F B T) {z : T ⊗[B] w208618 B F.coord} (hz : z ∈ 𝒟.v124024 (F.order + 2)) :
    ∃ s, w811641 F B T (F.order + 2) s = z := by
  refine LinearMap.mem_range.1 (((hg.2.2.2.2 _ (Nat.le_add_right _ 2)).2 z).1 fun c => ?_)
  have h := hz c
  rwa [hs.2.2.2.1, hs.2.2.2.2.1] at h

theorem w130220 : w594589 := by
  intro hL R K _ _ _ g F B T _ _ _ _ _ _ π 𝒟 μ t φ hg w926297 hs hμ hR hφ
  obtain ⟨f, hf⟩ : ∃ f : ℤ, f = F.w463037 + (g - 1 : ℤ) * F.w719261 := ⟨_, rfl⟩
  obtain ⟨w457948, w424745⟩ : ∃ w457948 : ℕ, w457948 = F.w463037 + g * F.w719261 := ⟨_, rfl⟩
  refine ⟨⟨fun β => ?_, fun x ω => ?_⟩, ?_⟩
  · rw [hμ.1 β, one_smul, map_prod]
    exact Finset.prod_congr rfl fun i _ => w046591 hφ (β i)
  · obtain ⟨E, j, l⟩ := x
    have hu : IsUnit (algebraMap B T (π.w382116.minor π.base)) := π.w401934.map _
    have w346771 : ∀ E', φ.w830426 (algebraMap B T (π.w382116.minor E')) =
        ((t ^ (w457948 : ℤ) : Tˣ) : T) * algebraMap B T (π.w382116.minor E') := fun E' => by
      rw [π.w414413, hR w457948 _ (w424745 ▸ (hL R K g F B π).1 E'), zpow_natCast,
        Units.val_pow_eq_pow_val]
    have w489992 : ∀ i, φ.onFun ((ω : Fin g → T ⊗[B] w208618 B F.coord) i) =
        ((t ^ w924379 F i : Tˣ) : T) • (φ.push ω : Fin g → T ⊗[B] w208618 B F.coord) i := by
      intro i
      simp only [w194980.w556910.push, hφ.2, Matrix.diagonal_apply, ite_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_smul, ← Units.val_mul, ← zpow_add,
        add_neg_cancel, zpow_zero, Units.val_one, one_smul]
    have w220495 : ∀ i, φ.w830426 (algebraMap B T (π.v010477 E j i)) •
        φ.onFun ((ω : Fin g → T ⊗[B] w208618 B F.coord) i) = ((t ^ ((w457948 : ℤ) + f) : Tˣ) : T) •
          (algebraMap B T (π.v010477 E j i) • (φ.push ω : Fin g → T ⊗[B] w208618 B F.coord) i) := by
      intro i
      rw [w489992, smul_smul, smul_smul]
      congr 1
      simp only [w689945.v010477, w689945.v668546, w678951, w924379]
      split_ifs <;> simp only [map_mul, mul_one, w346771]
      · rw [← hf, zpow_add, Units.val_mul]
        ring
      · rw [show (w457948 : ℤ) + f = w457948 + w457948 + -F.w719261 by rw [hf, w424745]; push_cast; ring,
          zpow_add, zpow_add, Units.val_mul, Units.val_mul]
        ring
    obtain ⟨s, hs₀⟩ := w221824 hs w926297 (Submodule.smul_mem _ (↑hu.unit⁻¹ : T)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (algebraMap B T (π.v010477 E j i))
        (ω.2 i trivial)))
    have w827117 : algebraMap B T (π.w382116.minor π.base) • w811641 F B T _ s =
        ∑ i, algebraMap B T (π.v010477 E j i) • (ω : Fin g → T ⊗[B] w208618 B F.coord) i := by
      rw [hs₀, smul_smul, IsUnit.mul_val_inv, one_smul]
    obtain ⟨s', w034153, w632917⟩ := w088099 hφ hR π l s
    have h₁ := congrArg φ.onFun w827117
    rw [w748451, w034153, w346771, map_sum] at h₁
    simp only [w748451, w220495, ← Finset.smul_sum] at h₁
    have w690525 : algebraMap B T (π.w382116.minor π.base) •
        w811641 F B T _ (((t ^ (-f) : Tˣ) : T) • s') =
          ∑ i, algebraMap B T (π.v010477 E j i) • (φ.push ω : Fin g → T ⊗[B] w208618 B F.coord) i := by
      calc _ = ((t ^ (-((w457948 : ℤ) + f)) : Tˣ) : T) • ((((t ^ (w457948 : ℤ) : Tˣ) : T) *
            algebraMap B T (π.w382116.minor π.base)) • w811641 F B T _ s') := by
            rw [map_smul, smul_smul, smul_smul, ← mul_assoc, ← Units.val_mul, ← zpow_add,
              show -((w457948 : ℤ) + f) + w457948 = -f by ring, mul_comm]
        _ = _ := by
            rw [h₁, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
              Units.val_one, one_smul]
    rw [hμ.2 E j l ω s w827117, hμ.2 E j l (φ.push ω) _ w690525, w632917, map_smul, smul_eq_mul,
      ← mul_assoc, ← Units.val_mul, ← zpow_add]
    congr 1
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, hf]
    congr 2
    ring
  · obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [hφ.2, Matrix.det_diagonal, Fin.prod_univ_succ]
    simp only [w924379, Fin.val_zero, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte,
      neg_neg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 2
    push_cast
    ring

end w439130.w611278.w141474

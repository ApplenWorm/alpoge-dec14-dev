module
public import P.M11396

public section

noncomputable section

namespace w439130.w611278.w141474

open w439130.v587466 TensorProduct v160468

private theorem w252644 {B K : Type} [CommRing B] [Field K] [CharZero K] [Algebra B K]
    (D : Derivation B K K) (d : ℤ) (v : K) : D (2 ^ d * v) = 2 ^ d * D v := by
  simpa using map_ratCast_smul D K K ((2 : ℚ) ^ d) v

private theorem w341214 {R K B : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}
    {F : w558219 R K g} [CommRing B] [Algebra B K] (a : F.w069212) :
    F.scale ((w475831 B F.w867504 F.origin a : w208618 B F.coord) : K) =
      2 ^ (0 : ℤ) * ((w475831 B F.w867504 F.origin a : w208618 B F.coord) : K) := by
  simp [w475831, F.w262637]

private theorem w306402 {R K : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K]
    {g : ℕ} {F : w558219 R K g} {B T : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (hL : w110070) {π : w689945 F B}
    {𝒟 : w857924 F B T} (hs : π.w141924 𝒟) (i : Fin g) {d : ℤ} {v : w208618 B F.coord}
    (w573381 : F.scale v = 2 ^ d * (v : K)) :
    F.scale (𝒟.w452204 i v : K) = 2 ^ (d + w924379 F i) * (𝒟.w452204 i v : K) := by
  obtain ⟨hm, hf⟩ := hL R K g F B π
  have hg : 1 ≤ g := i.pos
  have key : F.scale (algebraMap B K (π.v668546 i)) * F.scale (𝒟.w452204 i v : K) =
      2 ^ (((F.w463037 + (g - 1) * F.w719261 : ℕ) : ℤ) + d) *
        (algebraMap B K (π.v668546 i) * 𝒟.w452204 i v) := by
    rw [← map_mul, hs.2.2.2.2.2.2, hf, w573381, w252644, ← hs.2.2.2.2.2.2,
      zpow_add₀ two_ne_zero, zpow_natCast]
    ring
  by_cases h0 : (i : ℕ) = 0
  · have hw : π.v668546 i = 1 := by simp [w689945.v668546, w678951, h0]
    rw [hw, map_one, map_one, one_mul, one_mul] at key
    rw [key]
    simp only [w924379, h0, ↓reduceIte]
    congr 2
    push_cast [Nat.cast_sub hg]
    ring
  · have hw : π.v668546 i = π.w382116.minor π.base := by simp [w689945.v668546, w678951, h0]
    have w713276 : algebraMap B K (π.v668546 i) ≠ 0 := hw ▸ (π.w401934.map _).ne_zero
    have hw' : algebraMap B K (π.v668546 i) = algebraMap R K (F.minor π.base) := by
      rw [hw, π.w414413, ← IsScalarTower.algebraMap_apply]
    rw [hw', hm] at key
    rw [hw'] at w713276
    refine mul_left_cancel₀
      (mul_ne_zero (pow_ne_zero (F.w463037 + g * F.w719261) two_ne_zero) w713276) ?_
    have e : ((F.w463037 + (g - 1) * F.w719261 :          ℕ) : ℤ) + d =
        ((F.w463037 + g * F.w719261 : ℕ) : ℤ) + (d        + w924379 F i) := by
      simp only [w924379, h0, ↓reduceIte]
      push_cast [Nat.cast_sub hg]
      ring
    rw [key, e, zpow_add₀ two_ne_zero, zpow_natCast]
    ring

theorem w980852 : w885828 := by
  intro hL hT R K _ _ _ _ g F B T _ _ _ _ _ _ π 𝒟 h _ Γ t σ hs hΓ hσ
  obtain ⟨γ, hγ⟩ := Γ.twist _ (Algebra.TensorProduct.includeRight (R := B) (A := T)).toRingHom
    (Units.map (algebraMap T (T ⊗[B] w208618 B F.coord)).toMonoidHom t)
  have hγ' (d : ℤ) (v : w208618 B F.coord) (w573381 : F.scale v = 2 ^ d * (v : K)) :
      γ v = ((t ^ d : Tˣ) : T) ⊗ₜ[B] v := by
    rw [hγ d v ((hΓ.2 d v).2 w573381), ← map_zpow, Units.coe_map]
    simp [Algebra.TensorProduct.algebraMap_apply]
  have w119278 : ((algebraMap T (T ⊗[B] w208618 B F.coord)).comp σ).comp (algebraMap B T) =
      γ.comp (algebraMap B (w208618 B F.coord)) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers h) (RingHom.ext fun r => ?_)
    obtain ⟨D, c, hc, rfl⟩ := F.exists_sum r
    simp only [RingHom.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hx : ((algebraMap B (w208618 B F.coord) (algebraMap R B (c d)) : w208618 B F.coord) :
        K) = algebraMap R K (c d) := (IsScalarTower.algebraMap_apply R B K (c d)).symm
    rw [hσ d (c d) (hc d), hγ' d _ (by rw [hx, zpow_natCast]; exact hc d),
      Algebra.algebraMap_eq_smul_one (A := w208618 B F.coord), tmul_smul,
      smul_tmul', Algebra.smul_def, zpow_natCast]
    simp [Algebra.TensorProduct.algebraMap_apply, mul_comm]
  obtain ⟨ψ, hψ⟩ := hT B T (w208618 B F.coord) _
    ((algebraMap T _).comp σ) γ fun b => RingHom.congr_fun w119278 b
  have w269974 (d : ℤ) (r : T) (v : w208618 B F.coord) (w573381 : F.scale v = 2 ^ d * (v : K)) :
      ψ (r ⊗ₜ v) = (((t ^ d : Tˣ) : T) * σ r) ⊗ₜ v := by
    simp [hψ, hγ' d v w573381, Algebra.TensorProduct.algebraMap_apply, mul_comm]
  have hu (u : (T ⊗[B] w208618 B F.coord)ˣ) : ψ u = (Units.map ψ.toMonoidHom u : _) := rfl
  have hfix (a : F.w069212) : Units.map ψ.toMonoidHom (w191057 F B T a) = w191057 F B T a :=
    Units.ext <| by
      change ψ (1 ⊗ₜ[B] (w475831 B F.w867504 F.origin a : w208618 B F.coord)) = 1 ⊗ₜ[B] _
      rw [w269974 0 1 _ (w341214 a)]
      simp
  have halg (r : T) : ψ (algebraMap T _ r) = algebraMap T _ (σ r) := by
    simpa [Algebra.TensorProduct.algebraMap_apply] using w269974 0 r 1 (by simp)
  have w291879 (i : Fin g) (s : T) (v : w208618 B F.coord) :
      𝒟.field i (s ⊗ₜ v) = s ⊗ₜ 𝒟.w452204 i v := by
    have e (w : w208618 B F.coord) : s ⊗ₜ[B] w = s • 𝒟.red w := by
      rw [hs.2.1, smul_tmul', smul_eq_mul, mul_one]
    rw [e, Derivation.map_smul, 𝒟.w056959, ← e]
  refine ⟨{ w830426 := σ
            onFun := ψ
            matrix := Matrix.diagonal fun i => ((t ^ (-w924379 F i) : Tˣ) : T)
            w333324 := halg
            w934828 := fun c z hz => ?_
            w560113 := fun c => by rw [hs.2.2.2.2.1 c, hu, map_inv, hfix]
            w162249 := fun i z => ?_ }, rfl, w269974, rfl⟩
  · rw [hs.2.2.2.1] at hz ⊢
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [hu, map_mul, map_inv, hfix, hfix]
      exact Algebra.subset_adjoin ⟨a, rfl⟩
    | algebraMap r => exact halg r ▸ Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact (map_add ψ x y).symm ▸ add_mem hx hy
    | mul x y _ _ hx hy => exact (map_mul ψ x y).symm ▸ mul_mem hx hy
  · simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul r v =>
      have w573381 : v ∈ AddSubgroup.closure (⋃ d, Γ.degree d) := Γ.w526588 ▸ trivial
      induction w573381 using AddSubgroup.closure_induction with
      | mem v w573381 =>
        obtain ⟨d, hd⟩ := Set.mem_iUnion.1 w573381
        have hd' := (hΓ.2 d v).1 hd
        rw [w269974 d r v hd', w291879, w291879, w269974 _ r _ (w306402 hL hs i hd'),
          smul_tmul', smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add,
          neg_add_cancel_comm_assoc]
      | zero => simp
      | add v w _ _ w573381 hw => simp only [tmul_add, map_add, smul_add, w573381, hw]
      | neg v _ w573381 => simp only [tmul_neg, map_neg, smul_neg, w573381]

end w439130.w611278.w141474

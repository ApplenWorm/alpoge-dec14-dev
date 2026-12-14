module
public import P.M19866

@[expose] public section

namespace w439130.w611278.w141474

open w439130.v587466 TensorProduct v160468

private theorem w021998 {B T M ι : Type} [CommRing B] [CommRing T] [Algebra B T]
    [AddCommGroup M] [Module B M] [Fintype ι] (l : ι → M →ₗ[B] B) (s : ι → M)
    (hs : ∀ m, m = ∑ i, l i m • s i) (t : T ⊗[B] M) :
    t = ∑ i, w811071 B T (l i) t • ((1 : T) ⊗ₜ[B] s i) := by
  induction t using TensorProduct.inductionOn with
  | tmul a m =>
    conv_lhs => rw [hs m, tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w811071, LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
      AlgebraTensorModule.rid_tmul, smul_tmul', smul_eq_mul, mul_one, smul_tmul]
  | add t t' ht ht' =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    rw [← ht, ← ht']

private theorem w522513 {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}
    {F : w558219 R K g} {B : Type} [CommRing B] [Algebra R B] [Algebra B K]
    (π : w689945 F B) (i : Fin g) : IsUnit (π.v668546 i) := by
  unfold w689945.v668546 w678951
  split_ifs
  exacts [isUnit_one, π.w401934]

theorem w699768 : w473165 := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ w926297 w592180 hμ
  classical
  obtain ⟨-, -, -, w003287, w937357, -, -⟩ := w592180
  obtain ⟨s, hs⟩ := π.w232816
  have w114966 : ∀ z, z ∈ 𝒟.v124024 (F.order + 2) ↔
      z ∈ LinearMap.range (w811641 F B T (F.order + 2)) := fun z => by
    rw [← (w926297.2.2.2.2 (F.order + 2) (by omega)).2 z]
    change (∀ c, 𝒟.pole c ^ (F.order + 2) * z ∈ 𝒟.w667821 c) ↔ _
    simp only [w937357, w003287]
  have w694793 : ∀ ω : Fin g → T ⊗[B] w208618 B F.coord,
      ω ∈ 𝒟.w382262 ↔ ∀ i, ω i ∈ LinearMap.range (w811641 F B T (F.order + 2)) := fun ω => by
    simp [w194980.w382262, Submodule.mem_pi, w114966]
  have w346771 := (hF B K _ _ g F.coord π.w382116 π.injective).2.2.1 π.base
  have w365541 : ∀ (ω : 𝒟.w382262) j l t, w811641 F B T _ t =
      algebraMap B T (π.v668546 j) • (ω : Fin g → T ⊗[B] w208618 B F.coord) j →
      μ.form (π.base, j, l) ω = w811071 B T (π.form l) t := fun ω j l t ht =>
    hμ.2 _ _ _ _ _ <| by
      rw [ht, smul_smul, ← map_mul, Finset.sum_eq_single j]
      · simp [w689945.v010477]
      · intro i _ hij
        simp [w689945.v010477, w346771, hij]
      · simp
  let c : Fin g → T := fun j => ((((w522513 π j).map (algebraMap B T)).unit)⁻¹ : Tˣ)
  have hc : ∀ j, c j * algebraMap B T (π.v668546 j) = 1 := fun j =>
    ((w522513 π j).map (algebraMap B T)).val_inv_mul
  let Φ : Fin g → T ⊗[B] w189907 B F.coord (F.order + 2) →ₗ[T] Fin g → T ⊗[B] w208618 B F.coord :=
    fun j => LinearMap.single T _ j ∘ₗ w811641 F B T _
  have hΦ : ∀ j t, Φ j t ∈ 𝒟.w382262 := fun j t => (w694793 _).2 fun i => by
    rcases eq_or_ne i j with rfl | hij
    · simp [Φ]
    · simp [Φ, hij]
  let ω : (Fin g → F.w400530) × Fin g × F.w042895 → 𝒟.w382262 := fun e =>
    if e.1 = π.base then c e.2.1 • ⟨_, hΦ e.2.1 (1 ⊗ₜ s e.2.2)⟩ else 0
  refine ⟨ω, fun η => ?_⟩
  have ht : ∀ j, ∃ t, w811641 F B T _ t =
      algebraMap B T (π.v668546 j) • (η : Fin g → T ⊗[B] w208618 B F.coord) j := fun j =>
    (w694793 _).1 (𝒟.w382262.smul_mem (algebraMap B T (π.v668546 j)) η.2) j
  choose t ht using ht
  have hj : ∀ j, ∑ l, μ.form (π.base, j, l) η • (ω (π.base, j, l) : Fin g → _) =
      Pi.single j ((η : Fin g → T ⊗[B] w208618 B F.coord) j) := fun j => by
    simp only [ω, ↓reduceIte, w365541 η j _ _ (ht j), Submodule.coe_smul, smul_comm _ (c j),
      ← Finset.smul_sum]
    rw [← Finset.sum_congr rfl fun l _ => (Φ j).map_smul _ _, ← map_sum,
      ← w021998 _ _ hs]
    simp only [Φ, LinearMap.comp_apply, LinearMap.single_apply, ht, ← Pi.single_smul, smul_smul,
      hc, one_smul]
  ext1
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single π.base fun E hE => by simp [ω, hE],
    Fintype.sum_prod_type, Submodule.coe_sum]
  simp only [Submodule.coe_sum, Submodule.coe_smul, hj, Finset.univ_sum_single]

end w439130.w611278.w141474

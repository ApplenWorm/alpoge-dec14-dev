module
public import P.M81526
public import P.M49692

@[expose] public section

noncomputable section
namespace w387988.w430892
open Module MvPolynomial

theorem w294965 : w458448 := by
  intro w566471 w733127 SL w753229 k _ _ r ι ρ hρ ω G w217862 w005232 E C K _ _ _ _ _ _ _ _ _ _ _ _ _ o ξ hξ hK hC m p e lam he w605702 w977828
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k E K, IsScalarTower.algebraMap_apply E C K,
      ← IsScalarTower.algebraMap_apply k E C]
  obtain ⟨n, w201981, w504440, hn, w994389, hψ⟩ := w566471 k r ι ρ hρ ω G w005232 E C K o ξ hξ hK hC p lam w605702
  obtain ⟨P, hP⟩ := w473788.v294081.w345183 (ω := ω) hρ hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  obtain ⟨ψ, w524576⟩ := w473788.v294081.w345183 (ω := ω) hρ w994389.2.2
    ⟨w201981, w994389.1, by rw [w994389.2.1]; exact one_ne_zero⟩
  obtain ⟨w453553, β, hβ, w117570⟩ := w473788.v294081.w940428 hρ
    ((n • @id (G.v294081 K) P - G.map hρ (IsScalarTower.toAlgHom k C K) (@id (G.v294081 C) ψ) : G.v294081 K) : ω.v294081 K)
  have w623360 : ∀ a (D : Derivation k K K), ω.v080867 a w453553 β D =
      n • ω.v080867 a o ξ D - ω.v080867 a w201981 (fun l => algebraMap C K (w504440 l)) D := by
    intro a D
    rw [← G.w326862 hρ a D w117570 hβ, map_sub, map_nsmul]
    dsimp only [id]
    rw [G.w326862 hρ a D hP hξ]
    exact congrArg _ (G.w326862 hρ a D (G.w508735 hρ (IsScalarTower.toAlgHom k C K) w524576)
      (w178686.w864281 (IsScalarTower.toAlgHom k C K) w994389))
  have w188910 : ∀ (D : Derivation E K K) i, ∑ a, lam i a • ω.v080867 a w453553 β D = 0 := by
    intro D i
    have hB : ∀ a, ω.v080867 a w453553 β D =
        n • ω.v080867 a o ξ D - ω.v080867 a w201981 (fun l => algebraMap C K (w504440 l)) D := fun a =>
      w623360 a (D.restrictScalars k)
    have hB' : ∑ a, lam i a • ω.v080867 a w453553 β D = n • ∑ a, lam i a • ω.v080867 a o ξ D -
        ∑ a, lam i a • ω.v080867 a w201981 (fun l => algebraMap C K (w504440 l)) D := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [hB a, smul_sub, smul_comm (lam i a) n]
    rw [hB', sub_eq_zero]
    obtain ⟨w922812, w436532, w567796⟩ := w671996.w741882 (C := C) hK
    obtain ⟨Dc, w063846, v, w378312, hD⟩ := w458448.w196601 w567796 D
    have w125360 : ∀ (z : Fin (r + 1) → K) o', ∑ a, lam i a • ω.v080867 a o' z D =
        ∑ j, D (algebraMap C K (w436532 j)) * ∑ a, lam i a • ω.v080867 a o' z (w063846 j) +
          ∑ a, lam i a • ω.v080867 a o' z v := by
      intro z o'
      have w745081 : ∀ a, ω.v080867 a o' z D =
          ∑ j, D (algebraMap C K (w436532 j)) * ω.v080867 a o' z (w063846 j) + ω.v080867 a o' z v := by
        intro a
        simp only [w473788.v080867]
        rw [Finset.sum_congr rfl fun l _ => congrArg (fun t => aeval z (ω.c a o' l) * t) (hD (z l))]
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      simp only [w745081, smul_add, Finset.sum_add_distrib, Finset.smul_sum, mul_smul_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    have w536362 : ∑ a, lam i a • ω.v080867 a w201981 (fun l => algebraMap C K (w504440 l)) v = 0 :=
      Finset.sum_eq_zero fun a _ => by
        simp only [w473788.v080867, Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, smul_zero]
    rw [w125360, w125360, w536362, w605702 v i, add_zero, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← w458448.w085128 ω lam w201981 w504440 (Dc j) (w063846 j) (w378312 j) i, hψ (w063846 j) (Dc j) (w378312 j) i,
      mul_smul_comm]
  have w326949 : ∀ j, ∃ D : Derivation E K K, ∀ a, ω.v080867 a w453553 β D = algebraMap E K (e j a) := by
    intro j
    obtain ⟨v, w573381⟩ := w977828 j
    refine ⟨((n : K)⁻¹ • v).restrictScalars E, fun a => ?_⟩
    have hB := w623360 a (((n : K)⁻¹ • v).restrictScalars k)
    have w890153 : ∀ (z : Fin (r + 1) → K) o', ω.v080867 a o' z (((n : K)⁻¹ • v).restrictScalars k) =
        (n : K)⁻¹ * ω.v080867 a o' z v := by
      intro z o'
      simp only [w473788.v080867, Derivation.coe_restrictScalars, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have w774950 : ω.v080867 a w201981 (fun l => algebraMap C K (w504440 l)) v = 0 := by
      simp only [w473788.v080867, Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero]
    have w143865 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    refine hB.trans ?_
    rw [w890153, w890153, w774950, w573381 a, mul_zero, sub_zero, nsmul_eq_mul]
    field_simp
  obtain ⟨K₀, _, _, _, _, w737203, ζ, hζ, w375782, hcov⟩ := w753229 k r ι ρ hρ ω G E K o ξ (P : G.v294081 K) hξ hP hK
  obtain ⟨q, hq, w721173⟩ := SL k r ι ρ hρ ω G w217862 E K K₀ m p e lam he w453553 β hβ w188910 w326949 w737203 ζ hζ w375782
  obtain ⟨N, s, x, hx, hint⟩ := hcov q hq
  have hxc : ∀ j, ω.w402805 w737203 (x j) := fun j => by
    refine ⟨hζ.1, ?_, fun i => ?_⟩
    · have := (hx j).2.1 (X w737203 - 1) (by simp [hζ.2.1])
      simpa [sub_eq_zero] using this
    · have := (hx j).2.1 (map (algebraMap k E) (ρ i)) (by rw [aeval_map_algebraMap]; exact hζ.2.2 i)
      rwa [aeval_map_algebraMap] at this
  have hxj : ∀ j (D : Derivation k K K), (∀ c : E, D (algebraMap E K c) = 0) → ∀ a,
      ω.v080867 a w737203 (x j) D = ω.v080867 a o ξ D := by
    intro j D hDE a
    obtain ⟨w041592, w660904, w336925, w317217⟩ := w473788.v294081.w940428 hρ (s j : ω.v294081 E)
    rw [← G.w326862 hρ a D (hx j).1 (hxc j)]
    erw [map_sub]
    rw [G.w326862 hρ a D hP hξ,
      G.w326862 hρ a D (G.w508735 hρ (IsScalarTower.toAlgHom k E K) w317217)
      (w178686.w864281 (IsScalarTower.toAlgHom k E K) w336925)]
    have h0 : ω.v080867 a w041592 (fun l => (IsScalarTower.toAlgHom k E K) (w660904 l)) D = 0 := by
      simp only [w473788.v080867, IsScalarTower.coe_toAlgHom', hDE, mul_zero, Finset.sum_const_zero]
    rw [h0, sub_zero]
  have hj : ∀ j : Fin N, ∃ (nn : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < nn ∧ ω.w402805 o' y ∧
      (∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (∑ a, lam i a • ω.v080867 a o' y D') = nn • ∑ a, lam i a • ω.v080867 a o ξ D) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → (∀ l, x j l ∈ O) → (aeval (x j) q)⁻¹ ∈ O →
        w737083 ω.Λ O fun l => algebraMap C K (y l) := by
    intro j
    have w000881 : ∀ q' : MvPolynomial (Fin (r + 1)) E,
        aeval (fun l => algebraMap K (AlgebraicClosure K) (x j l)) q' =
          algebraMap K (AlgebraicClosure K) (aeval (x j) q') := fun q' =>
      w458448.w075495 (IsScalarTower.toAlgHom E K (AlgebraicClosure K)) (x j) q'
    obtain ⟨w696705, η, hη, w293111, w282593⟩ := w721173 (AlgebraicClosure K) (fun l => algebraMap K _ (x j l))
      (fun q' h => by rw [w000881, (hx j).2.1 q' h, map_zero])
      (by rw [w000881]; exact (map_ne_zero _).2 (hx j).2.2)
    have hxv : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.v080867 a w737203 (x j) v = 0 := fun v i => by
      have := fun a => hxj j (v.restrictScalars k) (fun c => by
        rw [Derivation.coe_restrictScalars, IsScalarTower.algebraMap_apply E C K, Derivation.map_algebraMap]) a
      simp only [Derivation.coe_restrictScalars] at this
      rw [← w605702 v i]
      exact Finset.sum_congr rfl fun a _ => by rw [this a]
    obtain ⟨nn, o', y, hnn, hy, w580647, w198001⟩ := w458448.w653276 hρ G w217862 w733127 hC lam hxv
      (aeval (x j) q) hη (fun O h1 h2 h3 => w293111 O h1 h2 (by rwa [w000881])) w282593
    refine ⟨nn, o', y, hnn, hy, fun D D' w704827 i => ?_, w198001⟩
    rw [w580647 D D' w704827 i]
    have := fun a => hxj j (D.restrictScalars k) (fun c => by
      rw [Derivation.coe_restrictScalars, Derivation.map_algebraMap]) a
    simp only [Derivation.coe_restrictScalars] at this
    simp only [this]
  choose nn o' y hnn hy w580647 w198001 using hj
  refine ⟨N, nn, o', y, fun j => ⟨hnn j, hy j, w580647 j⟩, fun O hE w509855 => ?_⟩
  obtain ⟨j, w538510, w966650⟩ := hint O hE w509855
  exact ⟨j, w198001 j O hE w538510 w966650⟩

end w387988.w430892

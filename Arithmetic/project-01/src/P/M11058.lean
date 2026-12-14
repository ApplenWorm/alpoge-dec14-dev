import P.M22105
set_option autoImplicit false
noncomputable section
namespace w810138.w527224.w557516
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open w810138.w527224.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def w607794 (D : Module.End ℝ (w662671 g ℝ)) : Module.End ℝ (w662671 g ℝ) := (-(1 / 64) : ℝ) • ((D * D + (20 : ℝ) • 1) * D ^ 2)

open Polynomial in
theorem w154693 (D : Module.End ℝ (w662671 g ℝ)) (h : D * (D ^ 2 + 4) * (D ^ 2 + 16) = 0) :
    w607794 D * w607794 D = w607794 D ∧ D * w607794 D = D := by
  have ev : ∀ p q : ℝ[X], (∀ z : ℝ, p.eval z = q.eval z) → aeval D p = aeval D q :=
    fun p q h => by rw [Polynomial.funext h]
  have e0 : w607794 D = aeval D (C (-(1 / 64) : ℝ) * ((X * X + C 20) * X ^ 2)) := by
    simp only [w607794, aeval_mul, aeval_add, aeval_X_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_one_mul]
  have e1 : aeval D (X * (X ^ 2 + 4) * (X ^ 2 + 16) : ℝ[X]) = 0 := by
    simpa only [aeval_mul, aeval_add, aeval_X_pow, aeval_X, map_ofNat] using h
  have e2 := ev (X * (C (-(1 / 64) : ℝ) * ((X * X + C 20) * X ^ 2)))
    (X + C (-(1 / 64) : ℝ) * (X * (X ^ 2 + 4) * (X ^ 2 + 16))) fun z => by
      simp only [eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_ofNat]; ring
  rw [aeval_mul, ← e0, aeval_add, aeval_mul, e1, mul_zero, add_zero, aeval_X] at e2
  refine ⟨?_, e2⟩
  conv_lhs => lhs; rw [w607794]
  rw [smul_mul_assoc, pow_two, mul_assoc, mul_assoc, e2, ← pow_two]
  rfl

theorem w938262 (D : Module.End ℝ (w662671 g ℝ)) (y : w662671 g ℝ) :
    w607794 D y = (-(1 / 64) : ℝ) • (D (D (D (D y))) + (20 : ℝ) • D (D y)) := by
  simp only [w607794, pow_two, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply]

theorem w176201 {y : v460876 g ℝ → w662671 g ℝ} (h : Continuous y) : Continuous fun a => w387423 a a (y a) := by
  have h1 : Continuous fun a : v460876 g ℝ => w411305 a := (w447472 ℝ (g := g)).continuous_of_finiteDimensional
  exact (h1.matrix_mul h).sub (h.matrix_mul h1)

theorem w096876 (y : w662671 g ℝ) : Continuous fun a : v460876 g ℝ => w607794 (w387423 a a) y := by
  simp only [w938262]
  have h2 := w176201 (w176201 (continuous_const (y := y)))
  exact ((w176201 (w176201 h2)).add (h2.const_smul (20 : ℝ))).const_smul (-(1 / 64) : ℝ)

theorem w363849 {n : ℕ} (x : Fin n → w662671 g ℝ) (π : Module.End ℝ (w662671 g ℝ)) (hπ : π * π = π)
    (hst : ∀ i, π (x i) ∈ Submodule.span ℝ (Set.range x)) (K ε : ℝ)
    (hK : ∀ (t : Fin n → ℝ) (μ : ℝ), w488775 μ (∑ i, t i • x i) → ∀ i, |t i| ≤ K * μ) (hε : n * (K * ε) < 1)
    (h : ∀ i, w488775 ε (π (x i))) (i : Fin n) : π (x i) = 0 := by
  choose t ht using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hst i)
  have h1 : ∀ i j, |t i j| ≤ K * ε := fun i => hK _ _ (by rw [ht]; exact h i)
  ext p q
  have h2 : ∀ i, |π (x i) p q| ≤ K * ε * ∑ j, |π (x j) p q| := by
    intro i
    have e : π (x i) = ∑ j, t i j • π (x j) := by
      conv_lhs => rw [← hπ, Module.End.mul_apply, ← ht i, map_sum]
      simp only [map_smul]
    rw [e, Matrix.sum_apply, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (h1 i j) (abs_nonneg _)
  have h3 := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => h2 i
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have h4 : 0 ≤ ∑ j, |π (x j) p q| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h5 : ∑ j, |π (x j) p q| = 0 := le_antisymm (by nlinarith) h4
  exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h5 i (Finset.mem_univ _))

def w415405 : w662671 g ℝ →ₗ[ℝ] (w613553 g × w613553 g) × (w613553 g × w613553 g) → ℝ where
  toFun y a := y a.1 a.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem w841496 {n : ℕ} {B K : ℝ}
    (hg : ∀ x : Fin n → (w613553 g × w613553 g) × (w613553 g × w613553 g) → ℤ, (∀ i a, |(x i a : ℝ)| ≤ B) →
      LinearIndependent ℝ (fun i a => (x i a : ℝ)) →
        ∀ (t : Fin n → ℝ) (μ : ℝ), (∀ a, |∑ i, t i * x i a| ≤ μ) → ∀ i, |t i| ≤ K * μ)
    (x : Fin n → w662671 g ℤ) (hx : ∀ i, w488775 B (x i)) (hli : LinearIndependent ℝ fun i => w678029 (x i))
    (t : Fin n → ℝ) (μ : ℝ) (h : w488775 μ (∑ i, t i • w678029 (x i))) : ∀ i, |t i| ≤ K * μ := by
  refine hg (fun i a => x i a.1 a.2) (fun i a => ?_)
    (hli.map' w415405 (LinearMap.ker_eq_bot'.2 fun z hz => by ext p q; exact congrFun hz (p, q))) t μ fun a => ?_
  · have h1 := hx i a.1 a.2
    rwa [Int.norm_eq_abs] at h1
  · have h1 := h a.1 a.2
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, w678029, Matrix.map_apply, Real.norm_eq_abs] using h1

theorem w951387 (γ : w467740 g) (a : v460876 g ℝ) (v : w662671 g ℤ) {B E η m : ℝ} (hm : m = Fintype.card (w613553 g × w613553 g))
    (hB : 2 ≤ B) (ha : w488775 B a) (w747348 : w488775 E (w416691 γ)) (w583709 : w488775 E (w416691 γ⁻¹))
    (h1 : w488775 η ((w387423 (w919917 ℝ γ⁻¹ a) (w919917 ℝ γ⁻¹ a) ^ 2) (w678029 v))) :
    w488775 ((16 * m ^ 2 + 20) * B ^ 2 * (m * (m * (E * η) * E))) (w607794 (w387423 a a) (w678029 (w416691 γ * v * w416691 γ⁻¹))) := by
  have h2 : w678029 (w416691 γ) * (w387423 (w919917 ℝ γ⁻¹ a) (w919917 ℝ γ⁻¹ a) ^ 2) (w678029 v) * w678029 (w416691 γ⁻¹) =
      (w387423 a a ^ 2) (w678029 (w416691 γ * v * w416691 γ⁻¹)) := by
    rw [pow_two, pow_two, Module.End.mul_apply, Module.End.mul_apply, ← w177758, ← w177758, w571660, ← w064635,
      ← w064635]
  have c1 : w488775 E (w678029 (w416691 γ)) := w001993.2 w747348
  have c2 : w488775 E (w678029 (w416691 γ⁻¹)) := w001993.2 w583709
  have h3 := w267958 (w267958 c1 h1) c2
  have w802905 := w938285 ha
  rw [← hm] at h3 w802905
  rw [h2] at h3
  have w538570 := (((w802905.mul w802905).add (w175440.smul (20 : ℝ))).smul (-(1 / 64) : ℝ)).mono
    (K' := (16 * m ^ 2 + 20) * B ^ 2) (by
      rw [norm_neg, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
      nlinarith [sq_nonneg (m * B)])
  rw [w607794, ← smul_mul_assoc, Module.End.mul_apply]
  exact w538570 _ _ h3

theorem w143626 {X : Type} [TopologicalSpace X] {𝒯 : Set X} (hc : IsPreconnected 𝒯) {n : ℕ}
    (u : X → Fin n → w662671 g ℝ) (hu : ∀ i, ContinuousOn (fun t => u t i) 𝒯) {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ t ∈ 𝒯, (∀ i, w488775 ε (u t i)) → ∀ i, u t i = 0) {t₀ : X} (h₀ : t₀ ∈ 𝒯) (h0 : ∀ i, u t₀ i = 0) :
    ∀ t ∈ 𝒯, ∀ i, u t i = 0 := by
  let f : X → ℝ := fun t => ∑ a : Fin n × (w613553 g × w613553 g) × (w613553 g × w613553 g), ‖u t a.1 a.2.1 a.2.2‖
  have hfc : ContinuousOn f 𝒯 := continuousOn_finset_sum _ fun a _ =>
    ((continuous_id.matrix_elem a.2.1 a.2.2).norm).comp_continuousOn (hu a.1)
  have hf1 : ∀ t ∈ 𝒯, f t ≤ ε → ∀ i, u t i = 0 := fun t ht h => hz t ht fun i p q =>
    le_trans (Finset.single_le_sum (f := fun a : Fin n × (w613553 g × w613553 g) × (w613553 g × w613553 g) => ‖u t a.1 a.2.1 a.2.2‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ (i, p, q))) h
  have hf2 : ∀ t, (∀ i, u t i = 0) → f t = 0 :=
    fun t h => Finset.sum_eq_zero fun a _ => by rw [h, Matrix.zero_apply, norm_zero]
  intro t ht
  refine hf1 t ht ?_
  by_contra h
  obtain ⟨s, hs, h2⟩ := hc.intermediate_value h₀ ht hfc
    (show ε ∈ Set.Icc (f t₀) (f t) from ⟨by rw [hf2 t₀ h0]; exact hε.le, (not_le.1 h).le⟩)
  rw [hf2 s (hf1 s hs h2.le)] at h2
  exact hε.ne h2

open Pointwise in
theorem w300007 : w186321 := by
  intro l1 w079641 gram _ w395834 w658843 g
  obtain ⟨c₁, hs⟩ := w395834 g
  obtain ⟨c₂, hg⟩ := gram ((w613553 g × w613553 g) × (w613553 g × w613553 g))
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Fintype.card (w613553 g × w613553 g) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨c₃, h₃⟩ := w021302 (2 * (c₁ + 1) * ((16 * m ^ 2 + 20) * m ^ 2)) (2 + e * 2 + e * c₂)
  refine ⟨c₃ + c₁, ?_⟩
  intro G _ ρ 𝒯 A B η v F hA hB w965514 w573381 τ hτ w513829 h0 hη hw
  obtain ⟨w700477, n, w, hn, w721472, hli, w217862⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB w573381 fun a ha => by
    have h := w965514 a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact ⟨h.2, h.1, h.2, h.1⟩
  have hA' : ∀ γ : G, γ ∈ Submonoid.closure A⁻¹ := fun γ => by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _
  set y : G → w662671 g ℤ := fun γ => w416691 (ρ false γ) * v * w416691 (ρ false γ)⁻¹ with hy
  have hy1 : y 1 = v := by simp only [hy, map_one, inv_one, w513907, one_mul, mul_one]
  have hΛ : ∀ γ, ∀ z ∈ Set.range y, w416691 (ρ false γ) * z * w416691 (ρ false γ)⁻¹ ∈ Set.range y := by
    rintro γ _ ⟨δ, rfl⟩
    exact ⟨γ * δ, by simp only [hy, map_mul, _root_.mul_inv_rev, w027128, mul_assoc]⟩
  have hW : w869456 (Set.range y) = Submodule.span ℝ (Set.range fun i => w678029 (y (w i))) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
      have h := w217862 γ (hA' γ)
      rwa [w869456, ← Set.range_comp] at h
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩
  have hs0 : Stab (w387423 (w040329 (τ false)) (w040329 (τ false))) (Set.range y) := by
    refine fun z hz => (Submodule.span_le (p := (w869456 (Set.range y)).comap _)).2 ?_ hz
    rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ((w658843 g).2 G ρ 𝒯 F).2 false false _ hΛ τ hτ v ⟨1, hy1⟩ (by rw [h0]; exact Submodule.zero_mem _) γ
  have hs1 : ∀ τ' ∈ 𝒯, Stab (w387423 (w040329 (τ' false)) (w040329 (τ' false))) (Set.range y) := by
    intro τ' hτ' z hz
    have h := (w869456 (Set.range y)).add_mem (F.key false false _ hΛ τ' hτ' τ hτ z hz) (hs0 z hz)
    rwa [w769228, LinearMap.sub_apply, sub_add_cancel] at h
  have hB1 : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ hB1 (Nat.le_succ _)
  have w347809 : 2 ≤ B ^ e := hB.trans (le_self_pow₀ hB1 (by rw [he]; exact Nat.succ_ne_zero _))
  have w216465 := w841496 ((hg _ w347809).1 n) (fun i => y (w i)) (fun i => w006661 (w700477 _ _ (w721472 i)).1 hBe) hli
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (B ^ e) ^ c₂ := ⟨_, rfl⟩
  rw [← hK] at w216465
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * (c₁ + 1) * K) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hq := fun τ' (hτ' : τ' ∈ 𝒯) => w154693 _ (w851677 _ ((l1 g).1 _ (F.mem τ' hτ' false)).1)
  have hz : ∀ τ' ∈ 𝒯, (∀ i, w488775 ε (w607794 (w387423 (w040329 (τ' false)) (w040329 (τ' false))) (w678029 (y (w i))))) →
      ∀ i, w607794 (w387423 (w040329 (τ' false)) (w040329 (τ' false))) (w678029 (y (w i))) = 0 := by
    intro τ' hτ'
    refine w363849 _ _ (hq τ' hτ').1 (fun i => ?_) K ε w216465 ?_
    · rw [← hW, w938262]
      have h := hs1 τ' hτ'
      have h2 := h _ (h _ (Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩))
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (h _ (h _ h2)) (Submodule.smul_mem _ _ h2))
    · have h1 : (n : ℝ) ≤ c₁ := by exact_mod_cast hn
      have h2 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
      rw [hε, mul_one_div, ← mul_div_assoc, div_lt_one (by positivity)]
      exact mul_lt_mul_of_pos_right (by linarith) hK0
  have w551961 := hz τ hτ fun i p q => by
    obtain ⟨L, w831488, hL2, w643367⟩ := w721472 i
    have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
      rw [List.length_reverse, List.length_map]; exact w831488.trans (Nat.le_add_left _ _), fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
        exact hL2 b hb, by rw [← w643367, List.prod_inv_reverse]⟩
    rw [map_inv, (w982188 w079641 _ (F.mem τ hτ false)).2] at h1
    have w458178 : 0 ≤ η := (norm_nonneg _).trans (h1 p q)
    obtain ⟨-, w747348, w583709⟩ := w700477 _ _ (w721472 i)
    refine le_trans (w951387 _ _ v hm hB w513829 (w006661 w747348 hBe) (w006661 w583709 hBe) h1 p q) ?_
    rw [hε, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans
      (pow_le_pow_right₀ hB1 (Nat.le_add_right c₃ c₁))) w458178).trans hη)
    rw [pow_add, pow_add, pow_mul, pow_mul, ← hK]
    generalize B ^ e = E
    ring
  have hcx : ContinuousOn (fun τ' : Bool → w300491 g => w040329 (τ' false)) 𝒯 :=
    (l1 g).2.2.1.comp (continuous_apply false).continuousOn fun t ht => F.mem t ht false
  have w264725 := w143626 F.conn (fun τ' i => w607794 (w387423 (w040329 (τ' false)) (w040329 (τ' false))) (w678029 (y (w i))))
    (fun i => (w096876 (w678029 (y (w i)))).comp_continuousOn' hcx) hε0 hz hτ w551961
  intro τ' hτ'
  have h2 : w607794 (w387423 (w040329 (τ' false)) (w040329 (τ' false))) (w678029 v) = 0 := by
    have h3 : w678029 v ∈ w869456 (Set.range y) := Submodule.subset_span ⟨_, ⟨1, hy1⟩, rfl⟩
    rw [hW] at h3
    refine LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker _)).2 ?_ h3)
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.2 (w264725 τ' hτ' i)
  rw [← (hq τ' hτ').2, Module.End.mul_apply, h2, map_zero]

end w810138.w527224.w557516

import P.M00159
import P.M20682
import P.M25477

set_option autoImplicit false
noncomputable section
namespace w399838.B.w105176
open Matrix w581521 w581521.L w581521.w926680 w581521.w926680.R
open w810138 (w300491 v460876 w613553 w499241 w040329 w814766 w163463 w238469 w550940 w465531)
open w299695 (E Le)
open W (w409063 w093127)
open w810138.w645496.T (w798397 w009280 w343131)
variable {g R : ℕ}

theorem v179057 {σ : w300491 g} (h : σ ∈ w499241 g) (w419095 : (w814766 σ)ᵀ = w814766 σ) {W : v460876 g ℝ} (s : w238469 W) :
    (w814766 σ)⁻¹ * Wᵀ * w814766 σ = w040329 σ * W * w040329 σ := ext_iff_trace_mul_right.2 fun Y => by
  rw [← w810138.w645496.T.v179057 w550940 h s, ← trace_transpose (Yᵀ * _)]
  simp only [transpose_mul, transpose_transpose, w419095, mul_assoc]
theorem w375114 (w886459 : w810138.w239677) (w407511 : w810138.w421812) (b : w299695.w524132 R) (w293067 : w434890 g R) (w011638 : g ≤ R) : ∀ σ ∈ w499241 g, ∃ δ : w810138.w467740 g,
    ∀ (ι : Type) (A : ι → v460876 g ℤ) (ν : ℝ), 0 < ν → (∀ u, w238469 (w163463 (A u)) ∧ v558972 (w040329 σ) (w163463 (A u)) ≤ ν ∧
      w040329 σ * w163463 (A u) * w040329 σ ∈ Submodule.span ℝ (Set.range fun u => w163463 (A u))) →
        ∀ u i j, |((δ.1 * A u * δ⁻¹.1) i j : ℝ)| ≤ E 7 R * ν := fun σ hσ => by
  obtain ⟨c, c0, c1, w293067⟩ := w293067
  obtain ⟨a, a1, a0, w886459⟩ := w886459 g c c0 R b w011638 c1
  obtain ⟨C, C1, w407511⟩ := w407511 (w613553 g) a a0 (E 2 R) (b.E 2) (by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact w299695.v791119 b (Le.add (.v570375 (w299695.w718892 1 w011638)) (.v570375 (w299695.w718892 1 w011638)))) a1
  rw [w299695.w579519] at C1
  obtain ⟨δ, r⟩ := w293067 σ hσ
  refine ⟨δ, fun ι A ν w095620 h u i j => le_trans ?_ (mul_le_mul_of_nonneg_right C1 w095620.le)⟩
  have w := (w886459 _ r).1
  have t : ∀ u, w163463 (δ.1 * A u * δ⁻¹.1) = w163463 δ.1 * w163463 (A u) * w163463 δ⁻¹.1 := fun u => by rw [w798397, w798397]
  have k : ∀ u, (w814766 (w810138.v089970 δ.1 σ))⁻¹ * (w163463 (δ.1 * A u * δ⁻¹.1))ᵀ * w814766 (w810138.v089970 δ.1 σ) =
      w163463 δ.1 * (w040329 σ * w163463 (A u) * w040329 σ) * w163463 δ⁻¹.1 := fun u => by
    rw [t, v179057 r.1 w.1 (w810138.w645496.T.w745746 δ (h u).1), w810138.w645496.T.w982188 w465531 δ hσ]
    simp only [mul_assoc, ← mul_assoc (w163463 δ⁻¹.1) (w163463 δ.1), w009280, one_mul]
  refine w407511 _ _ ν (Set.range fun u => δ.1 * A u * δ⁻¹.1) w w095620 ?_ _ ⟨u, rfl⟩ ?_ i j
  · rintro _ ⟨u, rfl⟩
    refine le_trans (le_of_eq ?_) (h u).2.1
    show ((w163463 (δ.1 * A u * δ⁻¹.1))ᵀ * _ * w163463 (δ.1 * A u * δ⁻¹.1) * _).trace = _
    rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, k, t, ← mul_assoc, trace_mul_comm _ (w163463 δ⁻¹.1), v558972]
    simp only [mul_assoc, ← mul_assoc (w163463 δ⁻¹.1) (w163463 δ.1), w009280, one_mul]
  · show _ * (w163463 (δ.1 * A u * δ⁻¹.1))ᵀ * _ ∈ _
    rw [k]
    exact Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap
      (LinearMap.mulRight ℝ (w163463 δ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (w163463 δ.1)) _)).2 (by
        rintro _ ⟨v, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨v, rfl⟩, t v⟩) (h u).2.2)
theorem v282031 {G ι : Type} [Group G] [Fintype ι] (H K : Subgroup G) (P : ℕ) (d : K → ι → ℤ) (b : ∀ a i, |(d a i : ℝ)| ≤ P)
    (k : ∀ a b, d a = d b → a.1 * b.1⁻¹ ∈ H) :
    ∃ T : Finset G, T.card ≤ (2 * P + 1) ^ Fintype.card ι ∧ ∀ γ ∈ K, ∃ t ∈ T, t⁻¹ * γ ∈ H := by
  classical
  obtain ⟨w674330, w399631⟩ := v498322 H K P d b k
  have : Finite (K ⧸ H.subgroupOf K) := Nat.finite_of_card_ne_zero w674330.ne'
  have := Fintype.ofFinite (K ⧸ H.subgroupOf K)
  refine ⟨Finset.univ.image fun p : K ⧸ H.subgroupOf K => (p.out : K).1,
    Finset.card_image_le.trans (Nat.card_eq_fintype_card.symm.trans_le w399631), fun γ m => ⟨_, Finset.mem_image_of_mem _
      (Finset.mem_univ (QuotientGroup.mk ⟨γ, m⟩)), ?_⟩⟩
  exact (QuotientGroup.eq (s := H.subgroupOf K)).1 (QuotientGroup.out_eq' (QuotientGroup.mk (⟨γ, m⟩ : K)))
theorem w133764 {D : w063846} {B : ℕ} {q : ℚ} {l : w427199 D.n ℚ} {r : Fin D.n → v460876 g ℚ} {τ : w295602 D.n ℝ → w300491 g} {y : w295602 D.n ℝ}
    (h : w775528 D l r τ B q) (fx : ∀ v, w093127 l *ᵥ v = v) (hy : y ∈ w409063 D (w093127 l)) (v : w295602 D.n ℝ) :
    w040329 (τ y) * w258383 r v * w040329 (τ y) = w258383 r (-(v + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v)) := by
  rw [map_neg, map_add, map_smul, ← w198630 h hy (fx (ad D.L ℝ y *ᵥ v))]
  exact w072120 ((w550940 g).1 _ (v458770 h hy)).1 (w198630 h hy (fx v))

end w399838.B.w105176

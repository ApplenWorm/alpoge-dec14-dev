import P.M60607
import P.M86570
import P.M47078
import P.M33189

namespace w595962.v240081

open w242173.K w123946 Module w544855

namespace w956239

variable {g k N : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ}

theorem w285369 (b : w529675 (Fin g) N) : w871485 N X.Ω b = v412643 X.Ω N (w837989 b) := by
  funext a
  have e : v382633 (w837989 b) = v749107 b := by ext <;> simp [v382633, w837989, v749107]
  rw [w871485, w791820 X.w499241, v412643, e]

theorem w187149 (N₀ : N ≠ 0) (b : w529675 (Fin g) N) : w888744 X.lattice N (w837989 b) := fun l hl => by
  obtain ⟨z, hz⟩ := w938414.w622947 (w938414.w454351 N₀ b) (X.le hl)
  exact ⟨z, by
    rw [← hz, w419095, w419095, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_dotProduct, ← smul_sub, nsmul_eq_mul]⟩

theorem w453399 (N₀ : N ≠ 0) (hN : Even N) (b : w529675 (Fin g) N) :
    w463289 X.Ω X.lattice (N ^ 2) (w871485 N X.Ω b) :=
  w285369 b ▸ w276911 hN (w187149 N₀ b)

theorem w701961 (X : w544855 g k Γ) {n : ℕ} (n₀ : n ≠ 0) :
    ∃ H : Subgroup Γ, H.index ≠ 0 ∧ H.index ≤ ((n * k) ^ (2 * g)).factorial ∧
      ∀ σ ∈ H, ∀ y, n • y = 0 → X.action σ y = y := by
  let T := {y : w811617 (Fin g) ⧸ X.lattice | n • y = 0}
  have : Finite T := Set.finite_of_encard_le_coe (X.w029741 n₀)
  have card : Nat.card T ≤ (n * k) ^ (2 * g) := by
    have := X.w029741 n₀
    rw [← Set.Finite.cast_ncard_eq ‹Finite T›] at this
    exact_mod_cast this
  let : MulAction Γ T :=
    { smul σ y := ⟨X.action σ y.1, (map_nsmul _ _ _).symm.trans (by rw [y.2, map_zero])⟩
      one_smul y := Subtype.ext congr($(map_one X.action) y.1)
      mul_smul σ τ y := Subtype.ext congr($(map_mul X.action σ τ) y.1) }
  refine ⟨(MulAction.toPermHom Γ T).ker, ?_, ?_, fun σ h y hy => congr(($h ⟨y, hy⟩).1)⟩
  · rw [Subgroup.index_ker]
    exact Nat.card_pos.ne'
  · rw [Subgroup.index_ker]
    exact (Subgroup.card_le_card_group _).trans (Nat.card_perm.trans_le (Nat.factorial_le card))

theorem w309773 {G : Type*} [Group G] (H : Subgroup G) (h : H.index ≠ 0) :
    H.normalCore.index ∣ H.index.factorial := by
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero h
  rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card, ← Nat.card_perm]
  exact Subgroup.card_subgroup_dvd_card _

end w956239

open w956239 in
theorem w528260 : w956239 := by
  unfold w956239 w895700
  intro g k Γ X N N₀ hN
  have k₀ := X.ne_zero
  obtain ⟨H, H₀, H₁, fix⟩ := w701961 X (n := 2 * (N ^ 2 * k ^ 2) ^ 2) (by positivity)
  have w990904 : ∀ σ ∈ H, ∃ c : ℂ, c ≠ 0 ∧
      ∀ b, w276763 σ.1 (X.action σ) (w871485 N X.Ω b) (c • w871485 N X.Ω b) := fun σ hσ => by
    obtain ⟨c, c₀, hc⟩ := w376132 (σ := σ) N₀ hN (fix σ hσ)
    exact ⟨c, c₀, fun b => by rw [w285369]; exact hc _ (w187149 N₀ b)⟩
  have ne : ∀ a, ∃ b, w871485 N X.Ω b a ≠ 0 := fun a => by
    by_contra! h
    exact w971493 X.w499241 hN N₀ ((N : ℝ) • a) (funext h)
  refine ⟨⟨N₀, hN, w453399 N₀ hN, H, H₀, w990904⟩, ne, fun d Γ₀ hd => ?_⟩
  have i₀ : (H.map Γ.subtype).index ≠ 0 := by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero H₀ Γ₀
  have dvd := w309773 _ i₀
  have c₀ : (H.map Γ.subtype).normalCore.index ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.factorial_ne_zero _) dvd
  have c₁ : (H.map Γ.subtype).normalCore.index ≤ (d * w933826 g k N).factorial := by
    refine (Nat.le_of_dvd (Nat.factorial_pos _) dvd).trans (Nat.factorial_le ?_)
    rw [Subgroup.index_map_subtype, mul_comm]
    exact Nat.mul_le_mul hd H₁
  obtain ⟨L, _, _, -, i, w444354, mem, -⟩ := w708887 _ c₀
  refine ⟨L, _, ‹_›, i, w444354.trans c₁, fun a ha => ?_⟩
  obtain ⟨b₀, h₀⟩ := ne a
  have fixed (b) : ∀ τ ∈ (H.map Γ.subtype).normalCore,
      τ (w871485 N X.Ω b a / w871485 N X.Ω b₀ a) = w871485 N X.Ω b a / w871485 N X.Ω b₀ a := by
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.1 (Subgroup.normalCore_le _ hτ)
    obtain ⟨c, c₀, hc⟩ := w990904 σ hσ
    obtain ⟨κ, w568087, hκ⟩ := ha σ N N₀ hN
    have e (b') : σ.1 (w871485 N X.Ω b' a) = κ * (c • w871485 N X.Ω b') a :=
      hκ _ _ (w453399 N₀ hN b')
        ((w168773 X.Ω X.lattice (N ^ 2)).smul_mem c (w453399 N₀ hN b')) (hc b')
    rw [Subgroup.coe_subtype, map_div₀, e, e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ w568087, mul_div_mul_left _ _ c₀]
  choose y hy using fun b => mem _ (fixed b)
  refine ⟨y, w871485 N X.Ω b₀ a, h₀, funext fun b => ?_⟩
  rw [Pi.smul_apply, Function.comp_apply, hy, smul_eq_mul]
  field_simp

end w595962.v240081

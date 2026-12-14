import P.M09421
import P.M02552
import P.M15561
import P.M07700
import P.M03077
import P.M19919
import P.M72377
import P.M17088
import P.M23316
import P.M50096

namespace w595962

open w807688 w242173.K w123946

variable {g k r : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem w317894 {p : ℕ} [Fact p.Prime] (ι : w340002 →+* PadicAlgCl p) {e : w340002 →+* ℂ} (L : w870640)
    [NumberField L] {x : ℂ} (h : ∀ (σ : RingAut ℂ) (s : v419327 L), (∀ z, σ (e z) = e (s.1 z)) → w963085 ι 1 s.1 → σ x = x) :
    ∃ y, e y = x ∧ ∃ w : L, ‖ι y‖ = ‖ι w‖ := by
  obtain ⟨n, y, hy⟩ := w985020 1 e.fieldRange fun σ o => h σ 1 (fun z => o _ ⟨z, rfl⟩) fun z _ => by simp
  rw [one_pow, pow_one] at hy
  have := w239205.T.w610023
  refine ⟨y, hy, w217432.w711555.w847113 L p ι y fun s hs => e.injective ?_⟩
  obtain ⟨σ, hσ⟩ := w240783 e (e.comp s.1.toRingHom)
  exact (hσ y).symm.trans (hy ▸ h σ s hσ hs)

theorem w544855.w616295 (X : w544855 g k Γ) {σ : Γ} {m : ℕ} (m₀ : m ≠ 0)
    (fix : ∀ y, (2 * (2 ^ 2 * k ^ 2 * m) ^ 2) • y = 0 → X.action σ y = y) {a b : w811617 (Fin g)} (ha : m • a ∈ w829584 _)
    (hb : m • b ∈ w829584 _) : σ.1 (w385834 X.Ω (v382633 a) / w385834 X.Ω (v382633 b)) = w385834 X.Ω (v382633 a) / w385834 X.Ω (v382633 b) := by
  have k₀ := X.ne_zero
  have n₀ : 2 ^ 2 * k ^ 2 * m ≠ 0 := by positivity
  have dual : w888744 X.lattice 2 0 := fun _ _ => ⟨0, by simp [w419095]⟩
  obtain ⟨d, d₀, hd⟩ := w376132 (X := X) (σ := σ) two_ne_zero even_two fun y hy => fix y (by
    rw [mul_pow _ m, ← mul_assoc, mul_comm, mul_smul, hy, smul_zero])
  have value {a : w811617 (Fin g)} (ha : m • a ∈ w829584 _) : σ.1 (w385834 X.Ω (v382633 a)) = d * w385834 X.Ω (v382633 a) := by
    obtain ⟨c, rfl⟩ := w892023.w547089 two_ne_zero a
    have mem : (2 ^ 2 * k ^ 2 * m) • c ∈ X.lattice := w996436 (m := k * (m * 2))
      (by simpa only [mul_smul] using X.exponent _ ha) ⟨2 * k, by ring⟩
    simpa [v412643, v159054, sym, w487470, w561525.w287139, w882731, -nsmul_eq_mul] using w134051 (a' := c)
      ((w168773 _ _ _).smul_mem d (w276911 even_two dual)) (hd 0 dual) n₀ mem (fix _ (by
        rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
          w246012 (mul_ne_zero two_ne_zero n₀)]))
  rw [map_div₀, value ha, value hb, mul_div_mul_left _ _ d₀]

private theorem w950810 {C : Type} [AddCommGroup C] {u : AddMonoid.End C} {A : ℕ} (A₀ : A ≠ 0)
    (h₁ : ∀ y, A • y = 0 → u y = y) (h₂ : ∀ (j : ℕ) y, r ^ j • y = 0 → u y = y) (j : ℕ) (y : C)
    (h : (A * r ^ j) • y = 0) : u y = y := by
  obtain ⟨i, c, hc, d, hd⟩ := w239205.T.w459602.v804236 (r := r) A A₀
  obtain ⟨s, t, one⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (i + j))
  have split : y = s • c • y + t • r ^ (i + j) • y := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, one, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (i + j) (c • y) (by
    rw [smul_smul, show r ^ (i + j) * c = d * (A * r ^ j) by
      rw [pow_add]; linear_combination r ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * r ^ (i + j) = r ^ i * (A * r ^ j) by ring, mul_smul, h, smul_zero])]

theorem w692113 (hr : 2 ≤ r) : w850717 r := fun K _ e g k X p _ ι nd w420516 cont => by
  have k₀ := X.ne_zero
  have r₀ : r ≠ 0 := by omega
  obtain ⟨a₀, c₀⟩ := not_forall.1 (mt (w416337 X.w499241 X.w499241.w499379) fun z =>
    w554083 X.w499241 one_ne_zero 0 (funext fun a => by simp [v412643, v159054, z]))
  obtain ⟨m, m₀, hm⟩ := w044336 a₀
  have key (N : ℕ) (N₀ : N ≠ 0) : ∃ (L : w870640) (_ : NumberField L), ∀ a j, (N * r ^ j) • a ∈ w829584 _ →
      ∃ y, e y = w385834 X.Ω (v382633 a) / w385834 X.Ω (v382633 a₀) ∧ ∃ w : L, ‖ι y‖ = ‖ι w‖ := by
    have A₀ : 2 * (2 ^ 2 * k ^ 2 * (m * N)) ^ 2 ≠ 0 := by positivity
    obtain ⟨S, fix⟩ := cont _ A₀
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set w340002)) := IntermediateField.finiteDimensional_adjoin
      fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
    have : NumberField (K ⊔ .adjoin ℚ S : w870640) := ⟨⟩
    refine ⟨_, this, fun a j ha => w317894 ι _ fun σ s h f => X.w616295 (m := m * (N * r ^ j))
      (σ := ⟨σ, Set.forall_mem_image.2 fun z hz => by rw [h, s.2 z (le_sup_left (a := K) hz)]⟩) (by positivity)
      (fun y hy => w950810 A₀ (fix _ fun z hz => ?_) (w420516 _ _ h f) (2 * j) y
        ((congrArg (· • y) (by ring)).trans hy))
      (w996436 ha (dvd_mul_left _ _)) (w996436 hm (dvd_mul_right _ _))⟩
    rw [h, s.2 z (le_sup_right (a := K) (IntermediateField.subset_adjoin _ _ hz))]
  choose θ hθ using fun a => show ∃ y, e y = w385834 X.Ω (v382633 a) / w385834 X.Ω (v382633 a₀) by
    obtain ⟨N, N₀, hN⟩ := w044336 a
    obtain ⟨L, -, h⟩ := key N N₀
    exact (h a 0 (by rwa [pow_zero, mul_one])).imp fun _ => And.left
  have value (a) : w385834 X.Ω (v382633 a) = w385834 X.Ω (v382633 a₀) * e (θ a) := by rw [hθ, mul_div_cancel₀ _ c₀]
  obtain ⟨E, hE⟩ := w357067.K.w286251 e
  have w178655 : w702885 r (fun t => ι (E t)) fun a => ι (θ a) :=
    w702885.v074346 e.injective ι c₀ (by simpa only [hE, ← value] using w603196 X.w499241 r₀)
  obtain ⟨a₁, z₁, top⟩ := w178655.v928440 hr (w892023.w417666 nd) (w191950 X.w499241 hr e value ι) fun N N₀ => by
    obtain ⟨L, _, h⟩ := key N N₀
    refine (w663529.w739387 ι L).imp fun ρ hρ => ⟨hρ.1, fun a j ha => or_iff_not_imp_left.2 fun z => ?_⟩
    obtain ⟨y, hy, w, hw⟩ := h a j ha
    obtain rfl : y = θ a := e.injective (hy.trans (hθ a).symm)
    exact hw ▸ hρ.2 w fun o => z (by simpa [o] using hw)
  have pos := norm_pos_iff.2 z₁
  have ratio (a) : (w385834 X.Ω (v382633 a₁))⁻¹ * w385834 X.Ω (v382633 a) = e (θ a / θ a₁) := by
    rw [value a, value a₁, inv_mul_eq_div, mul_div_mul_left _ _ c₀, map_div₀]
  refine ⟨(w385834 X.Ω (v382633 a₁))⁻¹, ⟨(r : w340002)⁻¹, w584839.2 (by simp [w892023.w417666 nd]), by simp⟩,
    fun t => ⟨E t, w584839.2 (w264821.w769824 w178655 t).le, hE t⟩, fun a => ⟨one_ne_zero, fun b => ⟨_, w584839.2 ?_,
      ((div_one _).trans (ratio _)).symm⟩, ?_⟩⟩
  · rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (top _).1 pos.le
  obtain ⟨b, hb, eq⟩ := (top a).2
  obtain ⟨c, hc⟩ := w938414.w831976 r₀ hb
  have := congrArg norm (w178655.w443008 (a + w837989 c) _ hc)
  rw [add_add_sub_cancel, norm_mul, w264821.w769824 w178655, one_mul, eq] at this
  have one : ‖ι (θ (a + w837989 c) / θ a₁)‖ = 1 := by rw [map_div₀, norm_div, ← this, div_self pos.ne']
  refine ⟨c, fun z => ?_, (θ (a + w837989 c) / θ a₁)⁻¹, w584839.2 ?_, by simp only [ratio, map_inv₀, one_div]⟩
  · simp [(map_eq_zero e).1 ((ratio _).symm.trans z)] at one
  · rw [map_inv₀, norm_inv, one, inv_one]

end w595962

import P.M34288
import P.M15100
import P.M15561
import P.M50096

namespace w595962

open w242173.K w123946 Module

variable {g k N q q' r : ℕ} {ι : Type} {X : w544855 g k ⊤} {ψ : ι → V (Fin g) → ℂ} {E : V (Fin g) → ℂ}
  {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem w544855.w029741 {Γ : Subgroup (RingAut ℂ)} (X : w544855 g k Γ) {n : ℕ} (n₀ : n ≠ 0) :
    {y : w811617 (Fin g) ⧸ X.lattice | n • y = 0}.encard ≤ ((n * k) ^ (2 * g) : ℕ) := by
  have m₀ : n * k ≠ 0 := mul_ne_zero n₀ X.ne_zero
  refine (Set.encard_le_encard (t := (fun b : w529675 (Fin g) (n * k) => ((k • w837989 b : w811617 (Fin g)) : _ ⧸ X.lattice)) ''
    Set.univ) fun y hy => ?_).trans ((Set.encard_image_le _ _).trans_eq ?_)
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    have e : k • (k : ℚ)⁻¹ • a = a := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 X.ne_zero)]
    obtain ⟨b, hb⟩ := w938414.w831976 (c := (k : ℚ)⁻¹ • a) m₀ (by
      rw [mul_smul, e]
      exact X.le ((QuotientAddGroup.eq_zero_iff (n • a)).1 hy))
    refine ⟨b, trivial, (QuotientAddGroup.eq_iff_sub_mem.2 ?_).symm⟩
    simpa only [smul_sub, e] using X.exponent _ hb
  · simp [two_mul, pow_add]

private theorem w050230 {L Q : Type} [Field L] [CharZero L] [Group Q] [Finite Q] [MulSemiringAction Q L]
    (h : ∀ x : L, (∀ s : Q, s • x = x) → ∃ y : ℚ, y = x) :
    Module.Finite ℚ L ∧ IsGalois ℚ L ∧ finrank ℚ L ≤ Nat.card Q := by
  have := Fintype.ofFinite Q
  let e : ℚ ≃+* FixedPoints.subfield Q L := .ofBijective (algebraMap _ _) ⟨RingHom.injective _, fun x => by
    obtain ⟨y, hy⟩ := h x x.2
    exact ⟨y, Subtype.ext (by simpa using hy)⟩⟩
  have c : (algebraMap ℚ L).comp e.symm = (RingEquiv.refl L : L →+* L).comp (algebraMap _ L) :=
    RingHom.ext fun x => by
      obtain ⟨y, rfl⟩ := e.surjective x
      simp
  refine ⟨Module.Finite.of_equiv_equiv e.symm (.refl L) c, IsGalois.of_equiv_equiv (f := e.symm) (g := .refl L) c, ?_⟩
  rw [← Algebra.finrank_eq_of_equiv_equiv e.symm (.refl L) c, Nat.card_eq_fintype_card]
  exact FixedPoints.finrank_le_card Q L

theorem w708887 (H : Subgroup (RingAut ℂ)) [H.Normal] (h : H.index ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (i : L →+* ℂ), finrank ℚ L ≤ H.index ∧
      (∀ z, (∀ σ ∈ H, σ z = z) → z ∈ i.range) ∧ ∀ s : L ≃ₐ[ℚ] L, ∃ σ : RingAut ℂ, ∀ x, σ (i x) = i (s x) := by
  have : Finite (RingAut ℂ ⧸ H) := Nat.finite_of_card_ne_zero h
  let : MulSemiringAction (RingAut ℂ ⧸ H) (FixedPoints.subfield H ℂ) :=
    inferInstanceAs (MulSemiringAction (RingAut ℂ ⧸ H) (FixedPoints.subring ℂ H))
  obtain ⟨f, G, d⟩ := w050230 (L := FixedPoints.subfield H ℂ) (Q := RingAut ℂ ⧸ H) fun x hx => by
    obtain ⟨n, hn⟩ := w985020 1 (algebraMap ℚ ℂ).fieldRange (x := x) fun σ _ =>
      congrArg Subtype.val (hx (σ : RingAut ℂ))
    rw [one_pow, pow_one] at hn
    exact hn.imp fun y hy => Subtype.ext (by simpa using hy)
  have : Countable (FixedPoints.subfield H ℂ) := Finsupp.Countable.of_moduleFinite (R := ℚ)
  refine ⟨FixedPoints.subfield H ℂ, inferInstance, {}, G, Subfield.subtype _, d,
    fun z hz => ⟨⟨z, fun σ => hz σ σ.2⟩, rfl⟩, fun s => ?_⟩
  exact w240783 _ ((Subfield.subtype _).comp s.toRingEquiv.toRingHom)

private theorem w544855.w408342 (X : w544855 g k ⊤) {n : ℕ} (n₀ : n ≠ 0) :
    ∃ (H : Subgroup (RingAut ℂ)) (_ : H.Normal), H.index ≠ 0 ∧ H.index ≤ ((n * k) ^ (2 * g)).factorial ∧
      ∀ σ ∈ H, ∀ y, n • y = 0 → X.action ⟨σ, trivial⟩ y = y := by
  let T := {y : w811617 (Fin g) ⧸ X.lattice | n • y = 0}
  have : Finite T := Set.finite_of_encard_le_coe (X.w029741 n₀)
  have card : Nat.card T ≤ (n * k) ^ (2 * g) := by
    have := X.w029741 n₀
    rw [← Set.Finite.cast_ncard_eq ‹Finite T›] at this
    exact_mod_cast this
  let : MulAction (RingAut ℂ) T :=
    { smul σ y := ⟨X.action ⟨σ, trivial⟩ y.1, (map_nsmul _ _ _).symm.trans (by rw [y.2, map_zero])⟩
      one_smul y := Subtype.ext congr($(map_one X.action) y.1)
      mul_smul σ τ y := Subtype.ext congr($(map_mul X.action ⟨σ, trivial⟩ ⟨τ, trivial⟩) y.1) }
  refine ⟨(MulAction.toPermHom (RingAut ℂ) T).ker, inferInstance, ?_, ?_, fun σ h y hy => congr(($h ⟨y, hy⟩).1)⟩
  · rw [Subgroup.index_ker]
    exact Nat.card_pos.ne'
  · rw [Subgroup.index_ker]
    exact (Subgroup.card_le_card_group _).trans (Nat.card_perm.trans_le (Nat.factorial_le card))

private theorem w544855.w188078 {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ} {σ : Γ} {a : w811617 (Fin g)}
    (q : ℕ) (ha : X.action σ a = a) : ∃ c : ℂ, c ≠ 0 ∧ ∀ F F', w463289 X.Ω X.lattice q F' →
      w276763 σ.1 (X.action σ) F F' → σ.1 (F (v382633 a)) = c * F' (v382633 a) := by
  obtain ⟨n, n₀, hn⟩ : ∃ n ≠ 0, n • a ∈ w829584 (Fin g) := by
    have key (x : ℚ) (m : ℕ) (h : x.den ∣ m) : ∃ z : ℤ, m • x = z := by
      obtain ⟨c, rfl⟩ := h
      exact ⟨c * x.num, by simp [mul_comm x.den, mul_assoc]⟩
    refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, w938414.v509008.2 ⟨fun i => key _ _ ?_, fun i => key _ _ ?_⟩⟩
    · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
    · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _
  have m₀ : k * n ≠ 0 := mul_ne_zero X.ne_zero n₀
  have m₁ : 2 * (k * n) ≠ 0 := mul_ne_zero two_ne_zero m₀
  obtain ⟨a', h⟩ := w292467 (X := X) σ m₁ a
  have h₁ := w492574.v873494 m₁ (one_dvd _) h
  rw [w492574, Nat.cast_one, inv_one, one_smul, one_smul, ha] at h₁
  obtain ⟨l, hl, rfl⟩ : ∃ l ∈ X.lattice, a' = a + l := ⟨_, QuotientAddGroup.eq.1 h₁, (add_neg_cancel_left _ _).symm⟩
  refine ⟨(ex ((q : ℝ) * sym (v382633 l) (v382633 a)))⁻¹, inv_ne_zero (w561525.w714227 _), fun F F' h' c => ?_⟩
  have e : v382633 (a + l) = v382633 a + v382633 l := by ext <;> simp [v382633]
  rw [w134051 h' c m₀ (mul_smul k n a ▸ X.exponent _ hn) h, e, ← congrFun (h'.2 l hl) (v382633 a), v159054,
    inv_mul_cancel_left₀ (w561525.w714227 _)]

theorem w544855.w014242 (X : w544855 g k ⊤) (N₀ : N ≠ 0) (hN : Even N) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (i : L →+* ℂ),
      finrank ℚ L ≤ w933826 g k N ∧ Nonempty (X.w616018 N i) := by
  obtain ⟨H, _, H₀, H₁, fix⟩ := X.w408342 (n := 2 * (N ^ 2 * k ^ 2) ^ 2) (by have := X.ne_zero; positivity)
  obtain ⟨L, _, _, G, i, d, mem, ext⟩ := w708887 H H₀
  obtain ⟨ρ, hρ, -⟩ := X.w917216 N₀ hN
  obtain ⟨σ, σ₁, hσ⟩ : ∃ σ : (L ≃ₐ[ℚ] L) → (⊤ : Subgroup (RingAut ℂ)), σ 1 = 1 ∧ ∀ s x, (σ s).1 (i x) = i (s x) := by
    classical
    choose σ hσ using ext
    refine ⟨fun s => if s = 1 then 1 else ⟨σ s, trivial⟩, by simp, fun s x => ?_⟩
    beta_reduce
    split_ifs with h
    exacts [h ▸ rfl, hσ s x]
  have dual (b : w529675 (Fin g) N) : w888744 X.lattice N (w837989 b) := fun l hl => by
    obtain ⟨z, hz⟩ := w938414.w622947 (w938414.w454351 N₀ b) (X.le hl)
    exact ⟨z, by
      rw [← hz, w419095, w419095, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_dotProduct, ← smul_sub, nsmul_eq_mul]⟩
  let x (b : w529675 (Fin g) N) : w168773 X.Ω X.lattice (N ^ 2) := ⟨_, w276911 hN (dual b)⟩
  refine ⟨L, _, _, G, i, d.trans H₁, ⟨⟨fun s b => (ρ (σ s) (x b)).1, fun s b => (ρ (σ s) (x b)).2, fun b a => ?_,
    fun a ha => ?_⟩⟩⟩
  · have e : v382633 (w837989 b) = v749107 b := by ext <;> simp [v382633, w837989, v749107]
    rw [σ₁, map_one]
    simp [x, v412643, v159054, v779970, v761929,    w722466 X.w499241.1, e]
  have scale : ∀ τ ∈ H, ∃ c : ℂ, ∀ b, τ ((x b).1 (v382633 a)) = c * (x b).1 (v382633 a) := fun τ hτ => by
    obtain ⟨e, -, he⟩ := w376132 N₀ hN (fix τ hτ)
    obtain ⟨c, -, hc⟩ := w188078 (N ^ 2) (ha ⟨τ, trivial⟩)
    refine ⟨c * e, fun b => ?_⟩
    exact (hc _ _ (Submodule.smul_mem _ e (x b).2) (he _ (dual b))).trans (mul_assoc _ _ _).symm
  obtain ⟨κ, w568087, hκ⟩ : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ b, ∀ τ ∈ H, τ ((x b).1 (v382633 a) / κ) = (x b).1 (v382633 a) / κ := by
    by_cases z : ∀ b, (x b).1 (v382633 a) = 0
    · exact ⟨1, one_ne_zero, fun b τ _ => by rw [z, zero_div, map_zero]⟩
    obtain ⟨b₀, h₀⟩ := not_forall.1 z
    refine ⟨_, h₀, fun b τ hτ => ?_⟩
    obtain ⟨c, hc⟩ := scale τ hτ
    rw [map_div₀, hc, hc, mul_div_mul_left _ _ (left_ne_zero_of_mul (hc b₀ ▸ (map_ne_zero τ).2 h₀))]
  choose p hp using fun b => mem _ (hκ b)
  refine ⟨p, fun s => ?_⟩
  obtain ⟨c, c₀, hc⟩ := w188078 (N ^ 2) (ha (σ s))
  refine ⟨(σ s).1 κ / c, div_ne_zero ((map_ne_zero _).2 w568087) c₀, funext fun b => ?_⟩
  have k₀ := (map_ne_zero (σ s).1).2 w568087
  simp only [Pi.smul_apply, Function.comp, smul_eq_mul]
  rw [← hσ, hp, map_div₀, hc _ _ (ρ (σ s) (x b)).2 (hρ _ _)]
  field_simp

end w595962

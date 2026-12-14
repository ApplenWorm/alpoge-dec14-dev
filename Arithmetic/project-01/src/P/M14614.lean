import P.M46926
import P.M25865

namespace w595962

open Matrix w242173.K w123946 w892023 w217432 w357067 w357067.K

variable {L : w870640} [NumberField L] {e : w340002 →+* ℂ} {E : ℚ → w340002} {g p : ℕ} {X : Ab L e E (Fin g)} [Fact p.Prime]
  {ι : w340002 →+* PadicAlgCl p} {a₀ : w811617 (Fin g)}

omit [NumberField L] in
theorem v527728.v305604 (h : v527728 ι X.θ a₀) (t : p ≠ 3) {a a' : w811617 (Fin g)} {N : ℕ} (n : ¬ p ∣ N)
    (o : N • (a - a') ∈ w829584 _) {κ : w340002} (k : ∀ b, ‖ι (w972854 9 E X.θ a b - κ * w972854 9 E X.θ a' b)‖ < ‖ι (X.θ a₀)‖) :
    a - a' ∈ w829584 _ := by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := w663529.v485645 ι
  have m₀ := h.1
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 m₀)
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (w295732 (w869264 X.w457948) s).le⟩
  let ϑ (c : w811617 (Fin g)) : R := ⟨X.θ c / X.θ a₀, (hR _).2 (by
    rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (h.2 c).1 pos.le)⟩
  have hθ (c) : X.θ c = X.θ a₀ * ϑ c := (mul_div_cancel₀ _ m₀).symm
  have w178655 : w702885 3 (fun s => ρ (w s)) fun c => ρ (ϑ c) :=
    w702885.v074346 (f := R.subtype) R.subtype_injective ρ m₀ (by
      have := X.w691979.w178655 3 (by decide)
      rwa [funext hθ] at this)
  have three : ((3 : ℕ) : F) ≠ 0 := fun q =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 ((CharP.cast_eq_zero_iff F p 3).1 q))
  have supp : w359708 3 fun c => ρ (ϑ c) := fun c => (h.2 c).2.imp fun b hb => ⟨hb.1, fun q => by
    have := (hρ _).1 q
    rw [map_div₀, norm_div, hb.2, div_self pos.ne'] at this
    exact lt_irrefl _ this⟩
  have prim : w841992 fun s => ρ (w s) := fun m hm => by
    have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have root : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_ (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.w457948.ex, w242173.K.ex]
      congr 1
      push_cast
      ring
    rw [← Polynomial.isRoot_cyclotomic_iff, ← Polynomial.map_cyclotomic m ρ]
    exact (root.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : w811617 (Fin g) → w529675 (Fin g) 9 → R,
      (∀ c b, w972854 9 (fun s => ρ (w s)) (fun c => ρ (ϑ c)) c b = ρ (x c b)) ∧ ∀ c b, w972854 9 E X.θ c b = X.θ a₀ * x c b :=
    ⟨fun c b => w (w419095 (w837989 b) (9 • c)) * ϑ (9 • c + w837989 b), fun c b => (map_mul ρ _ _).symm, fun c b => by
      rw [w972854, hθ (9 • c + w837989 b), mul_left_comm, MulMemClass.coe_mul]⟩
  have w305471 (b) : ‖ι (x a b - κ * x a' b)‖ < 1 := by
    have := k b
    rwa [v', v', mul_left_comm, ← mul_sub, map_mul, norm_mul, mul_lt_iff_lt_one_right pos] at this
  have law : w239205.T.w462184 3 (w972854 9 (fun s => ρ (w s)) fun c => ρ (ϑ c)) := w239205.T.w389528 w178655 (by decide) three supp
  have κ₁ : κ ∈ R := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (law.ne a')
    rw [v] at hb
    have := (hR _).1 (R.sub_mem (x a b).2 ((hR _).2 (w305471 b).le))
    rw [sub_sub_cancel, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 hb))).trans this)
  obtain ⟨d, hd⟩ := w239205.T.w412147.w804858 law (a := a) (a' := a') (c := ρ ⟨κ, κ₁⟩) (funext fun b => by
    rw [Pi.smul_apply, v, v, smul_eq_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
    exact (hρ _).2 (w305471 b)) (-a')
  rw [add_neg_cancel, ← sub_eq_add_neg] at hd
  exact w239205.T.w954679 w178655 Nat.prime_three three supp prim (mt (CharP.cast_eq_zero_iff F p N).1 n) o hd

private theorem w225669 {τ : v419327 L} (f : w073952 X.Φ τ (2 * 9 ^ 2)) {a a' : w811617 (Fin g)} (u : X.Φ τ a = a') :
    ∃ c : w340002, ∀ b, τ.1 (w972854 9 E X.θ a b) = c * w972854 9 E X.θ a' b := by
  have h := X.w691979.w178655 2 le_rfl
  have nine : (9 : ℕ) ≠ 0 := by decide
  obtain ⟨m, m₀, hm⟩ := K.den a
  obtain ⟨U, u₁, w188269, u₃⟩ := w863283 X.w691979 τ (N := 2 * 9 ^ 2 * m) (by positivity)
  have ha : (2 * 9 ^ 2 * m) • a ∈ w829584 _ := w234642 (dvd_mul_left _ _) hm
  have w := w239205.T.w412147.w577316 h nine a' (QuotientAddGroup.eq_iff_sub_mem.1 ((w188269 a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := w136695.w454351 nine b
  obtain ⟨y, y₁, y₂, y₃⟩ := w286834 h nine (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 9 ^ 2 * m) • w837989 b ∈ w829584 _ := w234642 ⟨18 * m, by ring⟩ hb
  replace ha : (2 * 9 ^ 2 * m) • 9 • a ∈ w829584 _ := smul_comm 9 (2 * 9 ^ 2 * m) a ▸ nsmul_mem ha 9
  rw [w123946.w972854, w123946.w972854, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.w443008 _ _ y₁, ← mul_assoc, ← h.add, ← mul_one (E (w419095 (w837989 b) _)), ← y₃, ← h.add]
  congr 2
  simp only [w136695.w584172, map_add, LinearMap.add_apply]
  linear_combination w136695.w403633 y (9 • U a)

theorem v527728.w073952 (h : v527728 ι X.θ a₀) (t : p ≠ 3) {τ : v419327 L} (f : w963085 ι 1 τ.1) (fx : w073952 X.Φ τ 162)
    {N : ℕ} (n : ¬ p ∣ N) : w073952 X.Φ τ N := by
  intro y o
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, hc⟩ := w225669 fx q.symm
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 h.1)
  refine q.symm.trans (QuotientAddGroup.eq_iff_sub_mem.2 (h.v305604 t n (κ := c * X.θ a₀ / τ.1 (X.θ a₀))
    ((QuotientAddGroup.eq_zero_iff _).1 ?_) fun b => ?_)).symm
  · rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, q, smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  have := f (w972854 9 E X.θ a b / X.θ a₀) (by
    rw [map_div₀, norm_div, w972854, map_mul, norm_mul, w295732 (w869264 X.w457948), one_mul]
    exact div_le_one_of_le₀ (h.2 _).1 pos.le)
  rw [← mul_lt_iff_lt_one_right pos, ← norm_neg (ι (_ - _)), ← norm_mul, ← map_neg, ← map_mul, map_div₀ τ.1, hc] at this
  convert this using 3
  have := h.1
  field_simp
  ring

omit [NumberField L] in
private theorem w516952 {τ : v419327 L} {A : ℕ} (hA : A ≠ 0) (h₁ : w892023.w073952 X.Φ τ A)
    (h₂ : ∀ j, w892023.w073952 X.Φ τ (3 ^ j)) (j : ℕ) : w892023.w073952 X.Φ τ (A * 3 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, d, hd⟩ := w239205.T.w459602.v804236 (r := 3) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have split : D = x • c • D + y • 3 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 3 ^ (k + j) * c = d * (A * 3 ^ j) by
      rw [pow_add]; linear_combination 3 ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 3 ^ (k + j) = 3 ^ k * (A * 3 ^ j) by ring, mul_smul, h, smul_zero])]

theorem w853522 (t : p ≠ 3) (u : ∀ τ : v419327 L, w963085 ι 1 τ.1 → ∀ j, w892023.w073952 X.Φ τ (3 ^ j)) :
    ∃ a₀, 3 • a₀ ∈ w829584 _ ∧ v527728 ι X.θ a₀ := by
  obtain ⟨a₀, z₀, w382937⟩ := (w973756 (X.w691979.w178655 3 (by decide)) ι).v928440 (by decide)
    (w417666 fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
    (w191950 X.w457948.sg (by decide) e X.w457948.w456816 ι) fun N N₀ => by
      obtain ⟨K, _, le, hK⟩ := w343615 X.w691979 (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, ρ₁, hρ⟩ := w663529.w739387 ι K
      refine ⟨ρ, ρ₁, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := w711555.w847113 K p ι (X.θ a) fun σ hσ =>
        w309150 X.w691979 (g := v163401 le σ) (m := N * 3 ^ j) (by positivity) (by
          rw [show 2 * (N * 3 ^ j) ^ 2 = 2 * N ^ 2 * 3 ^ (2 * j) by ring]
          exact w516952 (by positivity) (hK σ) (u _ hσ) _) ha
      by_cases w₀ : w = 0
      · left
        simpa [w₀] using hw
      · exact Or.inr (hw ▸ hρ w w₀)
  obtain ⟨b, b₁, b₂⟩ := (w382937 0).2
  rw [zero_add] at b₂
  refine ⟨b, b₁, fun d => z₀ (norm_eq_zero.1 (by rw [← b₂, d, map_zero, norm_zero])), ?_⟩
  rwa [b₂]

end w595962

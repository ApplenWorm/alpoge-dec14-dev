import P.M14091
import P.M25446

namespace w439130.w893729.w135607

open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain w285463

variable {F : Type} [Field F] [NumberField F] {C : w285463 F}

theorem mono {h h' : ℝ} (H : w262848 C h) (e : h ≤ h') : w262848 C h' :=
  fun E _ _ _ C' p S n hp hS => (H E C' p S n hp hS).trans (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _))

theorem w739387 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem v739766 {g : ℕ} (hg : 2 ≤ g) : ∃ c : ℝ, (2 * g + 1) / (g - 1) = c ∧ 0 < c ∧ c ≤ 5 ∧ c * (g - 1) = 2 * g + 1 := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have h : (0 : ℝ) < g - 1 := by linarith
  exact ⟨_, rfl, by positivity, by rw [div_le_iff₀ h]; linarith, div_mul_cancel₀ _ h.ne'⟩

theorem both {p q r : ℕ → ∀ (F : Type) [Field F] [NumberField F], w285463 F → ℝ → ℝ → Prop} (hp : w389579 p)
    (hq : w389579 q) (h : ∀ g, 2 ≤ g → ∃ u > (0 : ℝ), ∃ v > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F]
      (C : w285463 F) N e e', p g F C N e → q g F C N e' → r g F C N (u * e + v * e')) : w389579 r := by
  intro g d ε hg hε
  obtain ⟨u, u0, v, v0, h⟩ := h g hg
  obtain ⟨A, hA⟩ := hp g d (ε / (2 * u)) hg (by positivity)
  obtain ⟨B, hB⟩ := hq g d (ε / (2 * v)) hg (by positivity)
  refine ⟨u * A + v * B, fun F _ _ C S N hd hC hS hN => ?_⟩
  convert h F C N _ _ (hA F C S N hd hC hS hN) (hB F C S N hd hC hS hN) using 1
  field_simp
  ring

theorem v645221 (hD : w101177) :
    w389579 fun g _ _ _ C N e => v838020 C 2 - v838020 C 1 ≤ (2 * g - 2) * N + e := fun g d ε hg hε => by
  obtain ⟨B, hB⟩ := hD g d 2 ε hg le_rfl hε
  refine ⟨B, fun F _ _ C S N hd hC hS hN => ?_⟩
  have h1 := hB F C S (fun _ => 2 * g - 2) hd hC hS fun _ _ => Or.inl le_rfl
  rw [← Finset.mul_sum, ← mul_add, ← hN] at h1
  push_cast at h1
  linarith

theorem w428719 (hE : w102330) (f : w002254) : w389579 fun g F _ _ C _ e => v838020 C 2 - v838020 C 1 ≤
    (2 * g - 2) * Real.log |(discr F : ℝ)| +
      ∑ᶠ (l) (_ : v259673 C l ≠ 0), w514118 C l * Real.log (Ideal.absNorm l.asIdeal) + e := fun g d ε hg hε => by
  obtain ⟨B, hB⟩ := hE g d ε hg hε
  refine ⟨B, fun F _ _ C S N hd hC hS hN => ?_⟩
  obtain ⟨f1, f2⟩ := f F C
  have h1 := hB F C hd hC
  change _ ≤ _ + ∑ᶠ l ∈ {l | v259673 C l ≠ 0}, _ + _ at h1 ⊢
  rw [finsum_mem_eq_finite_toFinset_sum _ f1] at h1 ⊢
  simp only [add_mul _ ε, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have h2 : ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => by_contra fun h => f1.mem_toFinset.1 hl ((f2 l).2 (hS l h)))
      fun _ _ _ => Real.log_natCast_nonneg _
  rw [hN]
  linarith [mul_le_mul_of_nonneg_left h2 hε.le]

theorem w408426 (hL : w795810) (hD : w101177) : w321121 := both hL (v645221 hD) fun g hg => by
  obtain ⟨c, e, c0, -, c1⟩ := v739766 hg
  refine ⟨1, one_pos, c, c0, fun F _ _ C N _ _ h1 h2 => mono h1 ?_⟩
  rw [e]
  linarith [mul_le_mul_of_nonneg_left h2 c0.le, congrArg (· * N) c1]

theorem w814668 (hL : w795810) (hE : w102330) (f : w002254) : w176913 :=
  both hL (w428719 hE f) fun g hg => by
    obtain ⟨c, e, c0, -, c1⟩ := v739766 hg
    refine ⟨1, one_pos, c, c0, fun F _ _ C N _ _ h1 h2 => mono h1 ?_⟩
    rw [e]
    linarith [mul_le_mul_of_nonneg_left h2 c0.le, congrArg (· * Real.log |(discr F : ℝ)|) c1]

theorem w165262 {g : ℝ} (hg : 2 ≤ g) {x y D T e e' : ℝ} (h1 : 4 * (g - 1) * x ≤ g * y + e)
    (h2 : y ≤ (2 * g - 2) * D + T + e') :
    x ≤ g / 2 * D + g / (4 * (g - 1)) * T + (1 / (4 * (g - 1)) * e + g / (4 * (g - 1)) * e') := by
  have h : 0 < 4 * (g - 1) := by linarith
  have h' : g - 1 ≠ 0 := by linarith
  refine le_of_mul_le_mul_left
    (h1.trans ((add_le_add_left (mul_le_mul_of_nonneg_left h2 (by linarith)) e).trans_eq ?_)) h
  field_simp
  ring

theorem w961112 (hL : w700385) (hD : w101177) : w824275 := both hL (v645221 hD) fun g hg => by
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have h : (0 : ℝ) < g - 1 := by linarith
  refine ⟨1 / (4 * (g - 1)), by positivity, g / (4 * (g - 1)), by positivity, fun F _ _ C N _ _ h1 h2 => ?_⟩
  simpa only [mul_zero, add_zero] using w165262 g2 (T := 0) h1 (by rwa [add_zero])

theorem w308982 (hL : w700385) (hE : w102330) (f : w002254) : w881225 :=
  both hL (w428719 hE f) fun g hg => by
    have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
    have h : (0 : ℝ) < g - 1 := by linarith
    exact ⟨_, by positivity, _, by positivity, fun F _ _ C N _ _ h1 h2 => w165262 g2 h1 h2⟩

omit [NumberField F] in
theorem w162542 {O : ValuationSubring F} (h : w111095 C O 0) : w459834 C O 0 := by
  obtain ⟨ν, 𝒳, _, t, i, m, h, hm, -, hT⟩ := h
  refine ⟨𝒳, _, t, i, h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun k _ o => ?_⟩
  rw [Nat.cast_zero, nonpos_iff_eq_zero, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  intro p hp
  have := hT k o {p} (by simpa using hp)
  rw [Finset.sum_singleton] at this
  exact this.not_gt (one_div_pos.2 (Nat.cast_pos.2 (hm _)))

omit [NumberField F] in
theorem self : w285463.v624124 (𝟙 C.X) := by
  have e : Spec.map (CommRingCat.ofHom (algebraMap F F)) = 𝟙 _ := Spec.map_id _
  unfold w285463.v624124
  rw [e]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

theorem w443634 (hL : w176913) (f : w002254) (hS : w894380) : w456426 := by
  intro F _ _ g η hg hη
  obtain ⟨c, e, c0, -, c1⟩ := v739766 hg
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have g1 : (0 : ℝ) < g - 1 := by linarith
  obtain ⟨ε, ε0, rfl⟩ : ∃ ε > (0 : ℝ), η = (g - 1) * (2 * ε) := ⟨η / (2 * (g - 1)), by positivity, by field_simp⟩
  obtain ⟨A, hA⟩ := hL g (finrank ℚ F) ε hg ε0
  set D := Real.log |(discr F : ℝ)|
  obtain ⟨M, hM⟩ := exists_nat_ge (Real.exp (((4 * g + 2 + ε) * D + A) / ε))
  have fin : {l : HeightOneSpectrum (𝓞 F) | Ideal.absNorm l.asIdeal ≤ M}.Finite :=
    (Ideal.finite_setOf_absNorm_le M).preimage fun _ _ _ _ h => HeightOneSpectrum.ext h
  obtain ⟨n, T, hT⟩ := hS F fin.toFinset g hg
  refine ⟨n, T, fun C hC hν => hT C hC fun l hl => (f F C).2 l |>.1 (by_contra fun hb => hl ?_)⟩
  obtain ⟨f1, f2⟩ := f F C
  choose! k h1 h2 using hν
  have good : C.w392824 f1.toFinset := fun l hl => (f2 l).1 (by simpa using hl)
  have a1 := hA F C _ _ le_rfl hC good rfl F C (𝟙 _) f1.toFinset k self fun l hl => h1 l (f1.mem_toFinset.1 hl)
  change _ ≤ _ * (_ + _ * ∑ᶠ l ∈ {l | v259673 C l ≠ 0}, _ + _) at a1
  rw [finsum_mem_eq_finite_toFinset_sum _ f1, e, finrank_self, Nat.cast_one, one_mul] at a1
  have a3 : 2 * ε * ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) + c * ∑ l ∈ f1.toFinset,
      w514118 C l * Real.log (Ideal.absNorm l.asIdeal) ≤ ∑ l ∈ f1.toFinset, k l * Real.log (Ideal.absNorm l.asIdeal) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [← mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_right (le_of_mul_le_mul_left ?_ g1) (Real.log_natCast_nonneg _)
    linarith [h2 l (f1.mem_toFinset.1 hl), congrArg (· * w514118 C l) c1]
  have w560602 := Finset.single_le_sum (f := fun l : HeightOneSpectrum (𝓞 F) => Real.log (Ideal.absNorm l.asIdeal))
    (fun _ _ => Real.log_natCast_nonneg _) (f1.mem_toFinset.2 hb)
  rw [fin.mem_toFinset, Set.mem_setOf, ← Nat.cast_le (α := ℝ)]
  refine (Real.le_exp_of_log_le (w560602.trans ?_)).trans hM
  rw [le_div_iff₀ ε0]
  linarith

theorem w889300 (hD : w456426) : w512562 := by
  intro F _ _ g m hg hm
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => by simp [h] at hm)
  have w512593 : (0 : ℝ) < (g - 1) * m - (2 * g + 1) * 3 / m := by
    have := (Nat.cast_lt (α := ℝ)).2 hm
    push_cast [Nat.cast_sub (by omega : 1 ≤ g)] at this
    rw [sub_pos, div_lt_iff₀ m0]
    linarith
  obtain ⟨n, T, hT⟩ := hD F g _ hg w512593
  refine ⟨n, T, fun C hC hν => hT C hC fun l hl => ?_⟩
  obtain ⟨ν, h1, h2⟩ := hν l hl
  have w450665 : (1 : ℝ) ≤ ν := Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => hl
    (le_antisymm (iInf₂_le 0 (w162542 (by simpa [h] using h1))) bot_le))
  have a1 := ((w133511.w845604 F C l (hC ▸ hg)).2.2 _ h1).trans (w133511.w152516 (hC ▸ hg) (by positivity)).2
  have a2 := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ 2 * g + 1 by positivity)
  have a3 := mul_le_mul_of_nonneg_left w450665 w512593.le
  refine ⟨_, h2, ?_⟩
  rw [div_eq_mul_inv] at a2 a3 ⊢
  push_cast
  linarith

end w439130.w893729.w135607

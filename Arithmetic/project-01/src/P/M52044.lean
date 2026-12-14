import P.M62457
import P.M63091
import P.M12172

namespace w595962

open w242173.K w242173.K.w561525 w123946 Matrix

theorem w544855.w300059 {g k r t : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : w544855 g k Γ)
    (ht : g + k + r ≤ t) (r₀ : r ≠ 0) (hr : Even r) (h : ¬ X.w948751 r) :
    ∃ p, X.w826904 p (w486558 t).factorial ∧
      ∀ y ∈ X.v144756, ∃ a, (w486558 t).factorial • y = (p a : w811617 (Fin g)) := by
  unfold w486558
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H := (X.w671784 (r ^ 2)).comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * r : ℝ) • a ∈ H ↔ a ∈ X.w671784 (r ^ 2) := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • a ∈ X.w671784 (r ^ 2) ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := w107566 g (2 * (r * k)) X.Ω H
    {G | w884518 _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.w499241
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y => ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ := ((X.v262091 hF).v563462 r₀).w836453 X.w499241 (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀ (hy _ ⟨hu, fun a ha => mul_eq_zero_of_left (ha F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show w100696 g (2 * (r * k)) ^ 2 ≤
      w100696 t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold w100696
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (w100696 t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (w100696 t _ ^ 2).factorial = c at hd c₀ ⊢
  have low {a} (ha : a ∈ X.w988562) : a ∈ X.w201531 (r ^ 2) := fun _ _ _ z => z a ha
  have period {a} (ha : a ∈ X.lattice) : a ∈ X.w201531 (r ^ 2) := low fun σ => by
    rw [(QuotientAddGroup.eq_zero_iff a).2 ha, map_zero]
  replace index {a} (ha : a ∈ X.w201531 (r ^ 2)) : ∃ l, (c : ℝ) • (v382633 a - e (v382633 a)) = (k : ℝ) • w502884 l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 (X.w243562.2 ha))
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, w586524, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := w175901 (e := e) fun l => by
    obtain ⟨a, ha⟩ := w663529.w831424 (w103710 l)
    obtain ⟨l', hl'⟩ := index (period (X.exponent a (w663529.w495393.2 ⟨l, ha⟩)))
    rw [show v382633 (k • a) = k • v382633 a from map_nsmul w313896 k a, ha, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [w240570, w586524, w586524, ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  replace index {a} (ha : a ∈ X.w201531 (r ^ 2)) : c • a - p (c • a) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index ha
    obtain ⟨b, hb⟩ := w663529.w831424 (w103710 l)
    convert X.exponent b (w663529.w495393.2 ⟨l, hb⟩) using 1
    refine w663529.w055114 ?_
    rw [← hp, ← hb, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul w313896 c _).trans (((congrArg _ (map_sub w313896 _ _)).trans hl).trans
      (map_nsmul w313896 k b).symm)
  replace range (a) : p a ∈ X.w201531 (r ^ 2) := by
    rw [← X.w243562, ← mem, hp, ← map_smul]
    exact range _
  have w591926 (a b : w811617 (Fin g)) : sym (v382633 a) (v382633 b) = w419095 a b := by simp [sym, w419095, v382633, dotProduct]
  refine ⟨p, ⟨he.linear.imp fun A hA a => by rw [hp, hA], fun a b => ?_, fun a => w663529.w055114 ?_, ?_, fun l hl => ?_,
    fun σ a => ?_⟩, fun y hy => ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← w591926, ← w591926, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h fun F hF z => w416337 X.w499241 hF.1 fun a => ?_
    simpa using range a _ ⟨F, hF, rfl⟩ 0 fun m hm => by simpa using z m hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (index (period hl))
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • a)))
    refine ⟨c • b, .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2 (index (X.w959343 r₀ hr (range _) hb.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨c • a, QuotientAddGroup.eq_iff_sub_mem.2 (index (low hy))⟩

end w595962

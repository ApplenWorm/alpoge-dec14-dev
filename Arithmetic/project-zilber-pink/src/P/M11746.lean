import P.M74797
import P.M68769
import P.M10022

set_option autoImplicit false
namespace w299695.Q
open MvPolynomial w810138 w810138.w250134

theorem w754557 (p1 : w250134.w047994) {ι : Type} [Fintype ι] {P : MvPolynomial (Option ι) ℤ} {b : ℕ} {B : ℝ} (p0 : P ≠ 0)
    (h : w418758 P b B) : ∃ (n : ℤ) (Q : MvPolynomial ι ℤ), Q ≠ 0 ∧ w418758 Q b (B * (b + 1) ^ b) ∧
      ∀ y : ι → ℂ, aeval y Q = aeval (fun o : Option ι => n * o.elim 1 y) P := by
  have e : ∀ (n : ℤ) (y : ι → ℂ), aeval y (aeval (fun o : Option ι => (C n * o.elim 1 X : MvPolynomial ι ℤ)) P) =
      aeval (fun o : Option ι => n * o.elim 1 y) P := fun n y => (comp_aeval_apply _ _ P).trans
    (congrArg (aeval · P) (funext fun o => by cases o <;> simp))
  by_contra! a
  refine p0 (eq_zero_of_eval_zero_at_prod_finset P (fun _ => Finset.Icc 1 (b + 1 : ℤ)) (fun i => by
    simpa using Nat.lt_succ_of_le ((degreeOf_le_totalDegree P i).trans (p1 _ P _ _ h).1)) fun x hx => ?_)
  obtain ⟨a1, a2⟩ := Finset.mem_Icc.1 (hx none)
  have a3 : (x none : ℂ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  have w560602 : |(x none : ℝ)| * 1 ≤ b + 1 := by
    rw [mul_one]
    exact_mod_cast abs_le.2 ⟨by omega, a2⟩
  have w531508 := e (x none) fun i => x (some i) / x none
  rw [not_not.1 fun c => (a (x none) _ c ((h.comp (E := 1) (le_add_of_nonneg_left b.cast_nonneg) (Option.rec
    (((w418758.C _).mul w418758.v122109).mono (Nat.zero_le _) w560602) fun i => ((w418758.C _).mul (w418758.X i)).mono le_rfl w560602)).mono (one_mul b).le
      le_rfl)).elim fun y c => c (e _ y), map_zero] at w531508
  exact Int.cast_eq_zero.1 ((comp_aeval_apply x (Algebra.ofId ℤ ℂ) P).trans (Eq.trans (congrArg (aeval · P)
    (funext fun o => by cases o <;> simp [mul_div_cancel₀ _ a3])) w531508.symm))

theorem gen (w811016 : w753698) (a2' : v011509) (p2 : F.w260135) (w097175 : v824674) (al : w773193) (w684822 : w611102) {g M : ℕ}
    {𝒯 : Finset (Finset (w529675 g M))} (lv : w816164 g M 𝒯) (g1 : w818897 g M) {c₀ : w529675 g M}
    {τ : w300491 g} (hτ : τ ∈ w499241 g) (h0 : w814753 M τ c₀ ≠ 0) : ∃ p ∈ w499241 g, w814753 M p c₀ ≠ 0 ∧
      (∃ j : w468798.w612121 g → w529675 g M, AlgebraicIndependent ℚ (v455516 M c₀ p ∘ j)) ∧ ∀ Q : MvPolynomial (w529675 g M) F.w340002,
        aeval (v455516 M c₀ p) Q = 0 → ∀ τ ∈ w499241 g, w814753 M τ c₀ ≠ 0 → aeval (v455516 M c₀ τ) Q = 0 := by
  classical
  obtain ⟨s1, s2⟩ := (w684822 g M _ lv g1).sub _ (w684822 g M _ lv g1).top
  obtain ⟨w456038, w475049⟩ := p2 _ _ _ _ _ (w097175 g M _ lv)
  obtain ⟨p, hp, ge⟩ := w456038 _ F.w340002 s1 ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h)
  have p0 : w814753 M p c₀ ≠ 0 := fun h => h0 ((ge hτ).2 (w814753 M · c₀) ⟨1, X c₀, isHomogeneous_X _ _, fun m => by
    rw [← map_X F.w340002.subtype, coeff_map]; exact Subtype.prop _, funext fun _ => (eval_X _).symm⟩ h)
  obtain ⟨w087246, w105579⟩ := (w475049 s2 F.w340002 (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed p hp).2 c₀ p0
  rw [← ge.antisymm (Set.sep_subset _ _)] at w087246 w105579
  obtain ⟨𝔰, a1, a2, a3⟩ : ∃ 𝔰, w668408 𝔰 p ∧ v232593 𝔰 = w499241 g ∧ w457948 𝔰 p = g * (g + 1) / 2 := by
    first | exact ((w811016 g p).2.2.2 hp).2.2 | exact ((w811016 g p).2.2.2.2 hp).2.2
  obtain ⟨w747348, w583709, -⟩ := (w811016 g p).2.1 𝔰 a1
  have w462446 := ((al g M _ lv).1 𝔰 p w747348).2
  rw [← w583709, a2, (a2' g M _ lv).2.2.2.2.2.1 _ s1.1, a3] at w462446
  obtain ⟨j, hj⟩ := (w105579 (Fintype.card (w468798.w612121 g))).1 (le_of_le_of_eq (by
    rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Nat.choose_two_right, Fintype.card_fin, mul_comm]
    rfl) w462446.symm)
  refine ⟨p, hp, p0, ⟨j ∘ Fintype.equivFin _, (hj.restrictScalars (algebraMap ℚ F.w340002).injective).comp _ (Equiv.injective _)⟩,
    fun Q h τ a b => (eval_map _ _ Q).symm.trans (w087246.ge (Ideal.subset_span ⟨fun m => ?_, (eval_map _ _ Q).trans h⟩) _
      ⟨τ, ⟨a, b⟩, rfl⟩)⟩
  rw [coeff_map]
  exact Subtype.prop _

theorem w781123 (w811016 : w753698) (a2' : v011509) (p2 : F.w260135) (w097175 : v824674) (al : w773193) (w684822 : w611102) (p1 : w250134.w047994) : w099309 :=
    fun eq cut g M b G lv c₀ => by
  by_cases h0 : ∃ τ ∈ w499241 g, w814753 M τ c₀ ≠ 0
  swap
  · exact ⟨{1}, fun _ h => Finset.mem_singleton.1 h ▸ w418758.v122109.mono (Nat.zero_le _) (one_le_pow₀ one_le_two),
      fun τ a b => absurd ⟨τ, a, b⟩ h0, fun x h => absurd (h 1 (Finset.mem_singleton_self _)) (by simp)⟩
  obtain ⟨τ, h1, h2⟩ := h0
  obtain ⟨p, a1, a2, ⟨j, a3⟩, w560602⟩ := gen w811016 a2' p2 w097175 al w684822 G.w441847 G.w670872 h1 h2
  obtain ⟨w115494, w747348, w583709⟩ := eq g M lv c₀
  have M0 : 8 * M ^ 2 ≠ 0 := by have := G.v585129; positivity
  have hz : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    rw [show (8 * M ^ 2 : ℂ) = (8 * M ^ 2 : ℕ) by simp, ex, ← Complex.exp_nat_mul, mul_left_comm,
      mul_one_div_cancel (Nat.cast_ne_zero.2 M0), mul_one, Complex.exp_two_pi_mul_I]
  have a := fun j => Le.v570375 (j := j) (le_refl b)
  have l := fun j n (h : n ≤ 65536) => Le.v458496 (j := j) (R := b) h
  have n1 := w938564 G.w641148 (((a 0).add (l 0 1 (by norm_num))).mono (by norm_num))
  have w570428 := w938564 G.w641148 (((l 2 8 (by norm_num)).mul ((Le.v570375 G.le.1).pow (l 0 2 (by norm_num)))).mono (by norm_num))
  have w074350 := (w938564 G.w641148 ((((l 1 2 (by norm_num)).pow (a 1)).mul (((a 0).add (l 0 1 (by norm_num))).pow (a 1))).mono
    (by norm_num))).trans Nat.lt_two_pow_self.le
  have w809400 : E 5 (E 1 b) ≤ E 8 b := (w579519 5 1 b).trans_le (w848451 (by norm_num) b)
  have w888237 := G.w641148.E 1
  have w539055 := G.le.2
  generalize ex (1 / (8 * M ^ 2)) = ζ, E 1 b = R, E 8 b = R' at *
  obtain ⟨𝓔, c1, c2⟩ := cut (Option (w529675 g M)) _ (fun o => o.elim ζ (v455516 M c₀ p)) (some ∘ j) R w888237 (by
    simp only [Fintype.card_option, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, ← two_mul]
    omega) a3 (by
    rintro (_ | c)
    · exact ⟨X none ^ (8 * M ^ 2) - 1, fun h => by simpa [zero_pow M0] using congrArg constantCoeff h,
        (((w418758.X _).pow _).v121055 (w418758.v122109.mono (Nat.zero_le _) le_rfl)).mono (by omega) (by
          rw [one_pow, one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega)), by simp [hz]⟩
    obtain ⟨P, d1, d2, d3⟩ := G.w152799 fun o => o.elim c₀ fun o => o.elim c j
    obtain ⟨n, Q, e1, e2, w694113⟩ := w754557 p1 d1 d2
    refine ⟨Q, e1, e2.mono (by omega) (by exact_mod_cast w074350), (w694113 _).trans (Eq.trans (congrArg (aeval · P)
      (funext fun o => ?_)) (d3 p a1 (n / w814753 M p c₀)))⟩
    rcases o with _ | _ | i <;> simp [v455516, a2, div_mul_eq_mul_div, mul_div_assoc])
  obtain ⟨z, w337609⟩ : ∃ z : F.w340002, algebraMap _ ℂ z = ζ :=
    ⟨⟨ζ, mem_algebraicClosure_iff.2 (.of_pow (Nat.pos_of_ne_zero M0) (hz ▸ isAlgebraic_one))⟩, rfl⟩
  have e : ∀ (x : w529675 g M → ℂ) (P : MvPolynomial (Option (w529675 g M)) ℤ), aeval (fun o : Option (w529675 g M) => o.elim ζ x) P =
      aeval x (aeval (fun o : Option (w529675 g M) => o.elim (C z) X) P) := fun x P => Eq.trans (congrArg (aeval · P)
    (funext (Option.rec ((aeval_C x z).trans w337609).symm fun i => (aeval_X (R := F.w340002) x i).symm)))
      (comp_aeval_apply _ (aeval (R := F.w340002) x).toRingHom.toIntAlgHom P).symm
  exact ⟨𝓔, fun P h => (c1 P h).1.mono w809400 (pow_le_pow_right₀ one_le_two w809400), fun τ a b P h => (e _ P).trans (w560602 _
    ((e _ P).symm.trans (c1 P h).2) τ a b), fun x h => w583709 x fun P h' => c2 _ h P (w747348 p a1 a2 P h')⟩

end w299695.Q

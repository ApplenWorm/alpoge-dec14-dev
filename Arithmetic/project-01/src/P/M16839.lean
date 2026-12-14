import P.M05691
import P.M43923

namespace w595962

open w242173.K w439130.w611278 MvPolynomial w277889

variable {g M : ℕ}

private theorem w401746 (hM : M ≠ 0) (p : v697191 g M → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  let f : {s // p s} → w529675 (Fin g) M → w529675 (Fin g) M × Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ) :=
    fun s b => (s.1.map b, ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.w033751 b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| v697191.ext
    (funext fun b => congrArg Prod.fst (congrFun e b)) (funext fun b => congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (w529675 (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, e, Nat.card_eq_finsetCard]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem w089666 (hM : M ≠ 0) (s : v697191 g M) (b : w529675 (Fin g) M) :
    ‖s.phase b * w855666 (s.map b)‖ = 1 := by
  rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one (s.w033751 b) (by positivity),
    Complex.norm_eq_one_of_pow_eq_one (w864774 _) (by positivity), one_mul]

private theorem w921157 (hM : M ≠ 0) (s : v697191 g M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω)
    (b : w529675 (Fin g) M) : ‖s.null Ω b‖ = ‖w385834 Ω (v749107 (s.map b))‖ := by
  rw [v697191.null, w360781 h.1, ← mul_assoc, norm_mul, w089666 hM, one_mul]

private theorem w481928 (hM : M ≠ 0) (hL : w493923 g ≤ M) (s : v697191 g M)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (h : v354052 Ω) : 1 / 2 ≤ ‖s.null Ω‖ := by
  obtain ⟨b, hb⟩ := h.w801792 hL
  obtain ⟨a, rfl⟩ := s.surjective b
  exact (hb.trans_eq (w921157 hM _ h.w499241 a).symm).trans (norm_le_pi_norm _ a)

private theorem v016495 {s t : v697191 g M} {Ω W Z : Matrix (Fin g) (Fin g) ℂ} (hs : s.w891620 Ω W)
    (ht : t.w891620 Ω Z) : ∃ c : ℂ, c ≠ 0 ∧ s.null W = c • t.null Z := by
  obtain ⟨c, hc, h₁, -⟩ := hs
  obtain ⟨d, hd, k₁, -⟩ := ht
  exact ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, by rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]⟩

theorem w831122 (hL : w493923 g ≤ M) (h₄ : 4 ∣ M) : ∃ (S : Type) (_ : Fintype S)
    (X : System (Sym2 (Fin g)) (w935068 g M) S (w090824 g M)) (o : S), X.domain = {ξ | w421579 (v348260 M ξ)} ∧
      X.domain.Nonempty ∧ X.v439092 = w845944 g M ∧ X.w332782 id ∧ (∀ χ, w134742 χ → X.v774258 χ) ∧
      (∀ ξ, X.value o ξ = w667951 M (v348260 M ξ)) ∧
      ∀ s i, ∃ (c : ℂ) (j : w935068 g M), ∀ ξ, X.value o ξ i = c * X.value s ξ j := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold w493923; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)
  obtain ⟨fin, card⟩ := w401746 (g := g) hM v697191.v223920
  let := Fintype.ofFinite {s : v697191 g M // s.v223920}
  have w669257 : 4 * (g + 1).factorial ≠ 0 := by positivity
  let X : System (Sym2 (Fin g)) (w935068 g M) {s : v697191 g M // s.v223920} (w090824 g M) :=
    { domain := {ξ | w421579 (v348260 M ξ)}
      reduced := {ξ | v354052 (v348260 M ξ)}
      value := fun s ξ => s.1.null (v348260 M ξ)
      pos := by unfold w090824; positivity
      w455934 := by
        refine (Fintype.card_le_of_surjective _ Sym2.mk_surjective).trans (le_add_left ?_)
        rw [Fintype.card_prod, Fintype.card_fin]
        nlinarith
      w323271 := by
        rw [← Nat.card_eq_fintype_card, w090824]
        omega
      isOpen := w187598
      isPreconnected := w487032
      w633720 := fun ξ hξ => v354052.w499241 hξ
      w270036 := fun ξ hξ t ht => w048728 hξ ht
      w148789 := fun s b => by
        refine ((((w048753 g M (s.1.map b) none).v319878 (isOfFinOrder_iff_pow_eq_one.2
          ⟨_, by positivity, w864774 (s.1.map b)⟩)).v319878 (isOfFinOrder_iff_pow_eq_one.2
            ⟨_, by positivity, s.1.w033751 b⟩)).congr fun ξ hξ => ?_).mono (le_add_left (by nlinarith))
        rw [v697191.null, w360781 hξ.1, w722466 hξ.1, Option.elim_none, one_mul]
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨w005195, rfl⟩ := w615091 hM k₁.1
        exact ⟨w005195, k₁, v016495 h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := w453894 h₁
        obtain ⟨t, k₃, k₄⟩ := w423476 hM h₂ h₁ k₂
        obtain ⟨w005195, rfl⟩ := w615091 hM k₁.symm
        exact ⟨⟨t, k₃⟩, w005195, k₁, v016495 h₃ k₄⟩
      lower := fun ξ hξ t ht => by
        have im := ((w561484 g).w258963 _ hξ).shift (by simpa using w669257) (B := w090824 g M)
          (by rw [w090824]; omega) ht
        have k := w034953.v458770 (by positivity) im
        refine ⟨k, fun s => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_⟩
        rw [w921157 hM _ k, ← w279448 k.1]
        have e : ((2 * 12 ^ (4 * (g + 1).factorial * g) : ℕ) : ℝ) ≤ w090824 g M :=
          Nat.cast_le.2 (by rw [w090824]; omega)
        push_cast at e
        refine (w351552 w669257 im _ _).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (w481928 hM hL s.1 hξ) (Nat.cast_nonneg _)))
        linarith }
  obtain ⟨o, o₁, o₂⟩ := v697191.w280352 (g := g) (M := M)
  refine ⟨_, inferInstance, X, ⟨o, o₁⟩, rfl, ?_, Set.ext fun p => ⟨?_, ?_⟩, fun s ξ hξ u v hd => ?_,
    fun χ hχ s δ hδ => ?_, fun ξ => (o₂ _).1, fun s i => ?_⟩
  · have h : w421579 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := ⟨Matrix.isSymm_one.smul _, by
      convert Matrix.PosDef.one (n := Fin g) (R := ℝ) using 1
      ext i j
      by_cases e : i = j <;> simp [Matrix.one_apply, e]⟩
    obtain ⟨ξ, hξ⟩ := w615091 hM h.1
    exact ⟨ξ, show w421579 (v348260 M ξ) from hξ.symm ▸ h⟩
  · rintro ⟨s, ξ, hξ, c, hc, rfl⟩
    obtain ⟨Ω, h₁, d, hd, h₃, -⟩ := s.2.2 _ hξ
    exact ⟨Ω, h₁, c * d⁻¹, mul_ne_zero hc (inv_ne_zero hd), by rw [mul_smul, h₃, inv_smul_smul₀ hd]⟩
  · rintro ⟨Ω, h, c, hc, rfl⟩
    obtain ⟨ξ, rfl⟩ := w615091 hM h.1
    exact ⟨⟨o, o₁⟩, ξ, h, c, hc, congrArg (c • ·) (o₂ _).1.symm⟩
  · refine w526190 hM (v354052.w752385 hξ hL (w587005 v) (c := u) fun b => ?_)
    obtain ⟨a, rfl⟩ := s.1.surjective b
    have p0 : s.1.phase a * w855666 (s.1.map a) ≠ 0 := by
      rw [← norm_ne_zero_iff, w089666 hM]
      exact one_ne_zero
    have k := (hd a).const_mul (s.1.phase a * w855666 (s.1.map a))⁻¹
    simp only [X, id, v697191.null, w360781 (w587005 _), ← mul_assoc (s.1.phase a),
      mul_left_comm u, inv_mul_cancel_left₀ p0] at k
    simpa only [w945310] using k
  · obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 12 ^ (2 * (g + 1).factorial * g) := ⟨_, rfl⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.pi / (32 * (g + 1).factorial) := ⟨_, rfl⟩
    have ρ₀ : 0 < ρ := by rw [hρ]; positivity
    refine ⟨_, w118076 hM (w256963 g (C / (δ * (1 / 2)) / ρ)), fun ξ hξ => hξ.1.w499241,
      fun ξ hξ => norm_pos_iff.1 (one_half_pos.trans_le (w481928 hM hL s.1 hξ.1)), fun ξ hξ h => ⟨hξ, ?_⟩⟩
    obtain ⟨a, ha⟩ := s.1.w537560 χ hχ (v422919 4 (1, 0)) ⟨_, sub_zero _⟩
    have e := ((mul_le_mul_of_nonneg_left (w481928 hM hL s.1 hξ) hδ.le).trans (h a)).trans
      ((w921157 hM _ (v354052.w499241 hξ) _).trans_le (v354052.w233724 hξ ha))
    rw [← hC, ← hρ, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _), ← le_div_iff₀ (by positivity)] at e
    rw [le_div_iff₀' ρ₀]
    linarith [Real.add_one_le_exp (ρ * w090844 (v348260 M ξ))]
  · obtain ⟨j, rfl⟩ := s.1.surjective i
    refine ⟨(s.1.phase j)⁻¹, j, fun ξ => (congrFun (o₂ _).1 _).trans (inv_mul_cancel_left₀ (fun e => ?_) _).symm⟩
    simpa [e] using w089666 hM s.1 j

end w595962

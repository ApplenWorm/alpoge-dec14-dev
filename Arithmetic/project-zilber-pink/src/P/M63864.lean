import P.M87165
import P.M77670
import P.M42248
import P.M49751

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w837530.v593690
open Matrix Module w581521 w581521.L w175273 w175273.L w175273.D
open w581521.w234091.w236753 (v153280 w326895 w558391 v574918)
open w810138 (v460876 w300491 w613553 w467740 w238469 w499241 w040329 v886128 toR w654877)
open w399838 (w421579)
open w299695 (E Le)
open w056784.S (ad v665522 w613781)
attribute [local irreducible] w299695.E w299695.w731930

theorem w079850 (κ κ' : Type) [Fintype κ] [Fintype κ'] [DecidableEq κ] {c t : ℝ} (hc : 0 < c) (ht : 1 ≤ t) :
    ∀ (f : κ' → κ) (Q : Matrix κ' κ' ℝ) (R : Matrix κ κ ℝ) χ, f.Surjective → w654877 c Q (χ ∘ f) →
      (∀ m m', m ⬝ᵥ R *ᵥ m' = t * ((m ∘ f) ⬝ᵥ Q *ᵥ (m' ∘ f))) → w654877 (c / (t * ((Fintype.card κ' : ℝ) ^ 2 + 1))) R χ := by
  have w456038 : (1 : ℝ) ≤ t * ((Fintype.card κ' : ℝ) ^ 2 + 1) := one_le_mul_of_one_le_of_one_le ht (le_add_of_nonneg_left (by positivity))
  intro f Q R χ s ⟨w247127, w187560, w850106, w392929⟩ e
  have p : ∀ i, 0 < χ i := s.forall.2 w187560
  refine ⟨w307637 fun u v => ?_, p, fun i j => ?_, fun m => ?_⟩
  · rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, e, e, dotProduct_mulVec, ← mulVec_transpose, w247127, dotProduct_comm]
  · have : c * |(Pi.single i 1 ∘ f) ⬝ᵥ Q *ᵥ (Pi.single j 1 ∘ f)| ≤ ∑ _p : κ', ∑ _q : κ', χ i := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) hc.le).trans ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      by_cases u : f a = i <;> by_cases v : f b = j <;> simp [u, v, (p i).le]
      exact u ▸ w850106 a b
    rw [show R i j = Pi.single i 1 ⬝ᵥ R *ᵥ Pi.single j 1 by simp, e, abs_mul, abs_of_pos (one_pos.trans_le ht), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left this (zero_le_one.trans ht), p i]
  · obtain ⟨σ, r⟩ := s.hasRightInverse
    have n : ∀ i, 0 ≤ χ i * m i ^ 2 := fun i => mul_nonneg (p i).le (sq_nonneg _)
    have a1 : ∑ i, χ i * m i ^ 2 ≤ ∑ a, χ (f a) * m (f a) ^ 2 := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.map ⟨σ, r.injective⟩) fun a => n (f a))
      simp only [Finset.sum_map, Function.Embedding.coeFn_mk, r _]
    have a2 := (mul_le_mul_of_nonneg_left a1 hc.le).trans (w392929 (m ∘ f))
    have a3 := Finset.sum_nonneg (s := Finset.univ) fun i _ => n i
    rw [e]
    exact (mul_le_mul_of_nonneg_right (div_le_self hc.le w456038) a3).trans
      (a2.trans (le_mul_of_one_le_left ((mul_nonneg hc.le a3).trans a2) ht))
theorem w865416 (w624511 : w810138.w831177) {D D' E : w063846} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : w234091.w028215 e) {c : ℝ} (hc : 0 < c) :
    ∀ P P' (η : w473129 E.n) y y', η.1 = w234091.w283160 e P.1 P'.1 → D.v035323 P c y → D'.v035323 P' c y' → 
      E.v035323 η (c / (1 * ((Fintype.card (Fin D.n ⊕ Fin D'.n) : ℝ) ^ 2 + 1))) (w234091.v780494 e y y') := by
  have k := w079850 (Fin E.n) (Fin D.n ⊕ Fin D'.n) hc le_rfl
  refine fun P P' η y y' q ⟨m, χ, w⟩ ⟨m', χ', w'⟩ => ⟨(h.2.1 _ _).2 ⟨m, m'⟩, w234091.v780494 e χ χ', k e _ _ _ e.surjective
    ((funext w803533 : w234091.v780494 e χ χ' ∘ e = _).symm ▸ ((w624511 _ _ c _ χ hc w).2 _ χ' w').2) fun u v => ?_⟩
  obtain ⟨u, u', rfl⟩ := w738141 e u
  obtain ⟨v, v', rfl⟩ := w738141 e v
  have t : ∀ (A : w427199 D.n ℝ) B, (w234091.w283160 e A B).trace = A.trace + B.trace := fun A B => by
    simp [trace, ← e.sum_comp, w327368]
  rw [(funext w803533 : w234091.v780494 e u u' ∘ e = _), (funext w803533 : w234091.v780494 e v v' ∘ e = _), fromBlocks_mulVec, w747341, q,
    w234091.v747052.w759613 _ Int.cast_zero]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add, sumElim_dotProduct_sumElim, w747341, w928618, h.1, w560952,
    w234091.v747052.w832040, t]
  ring
theorem w926610 (a : w481439) {g : ℕ} {D : w063846} {b : Fin D.n → v460876 g ℤ} {π} (h : w558391 D b π) {c₁ : ℝ} (p₁ : 0 < c₁) :
    ∃ P : w473129 D.n, (∀ k i, ∃ p q, |P⁻¹.1 k i| = |b i p q|) ∧ ∀ τ ∈ w499241 g,
      w654877 c₁ (w810138.w814766 τ) (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im) →
        D.v035323 P (c₁ ^ 2 / ((2 * g + 2) * ((Fintype.card (w613553 g × w613553 g) : ℝ) ^ 2 + 1))) (π τ) := by
  have k₂ := w079850 (Fin D.n) (w613553 g × w613553 g) (t := 2 * g + 2) (pow_pos p₁ 2) (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])
  obtain ⟨f, P, s, ch, e⟩ := w584564 h.tov574918
  refine ⟨P, fun k i => ?_, fun τ t w => ⟨h.bij.1 t, ?_⟩⟩
  · obtain ⟨⟨p, q⟩, rfl⟩ := s k
    have u : P.1.map (Int.cast : ℤ → ℝ) * P⁻¹.1.map (Int.cast : ℤ → ℝ) = 1 :=
      (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (by rw [P.mul_inv]; exact Matrix.map_one _ Int.cast_zero Int.cast_one)
    have := congrFun₂ (e (P⁻¹.1.map Int.cast *ᵥ Pi.single i 1)) p q
    rw [mulVec_mulVec, u, one_mulVec, v153280, Fintype.linearCombination_apply_single, one_smul, of_apply, mulVec_single_one] at this
    change _ = ((P⁻¹.1 (f (p, q)) i : ℤ) : ℝ) at this
    refine ⟨p, q.swap, Int.cast_injective (α := ℝ) ?_⟩
    rw [Int.cast_abs, Int.cast_abs, ← this]
    rcases q with q | q <;> simp [J, mul_apply, one_apply]
  obtain ⟨χ, q⟩ := ch (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im)
  refine ⟨χ, k₂ f _ _ χ s (q.symm ▸ ((a.G.f.w032616 _ _ _ _ _ p₁ w).2 _ _ w).1) fun u v => ?_⟩
  have j := (((a.G.f.w079153 g).1 τ t).1)
  have j' : ∀ X : v460876 g ℝ, J (Fin g) ℝ * (J (Fin g) ℝ * X) = -X := fun X => by rw [← mul_assoc, J_squared, neg_one_mul]
  rw [w747341, w928618, w231499 h.tov574918, w231499 h.tov574918, h.w059037, h.w059037, show (u ∘ f) ⬝ᵥ _ *ᵥ (v ∘ f) = _ from w595371 (of fun p q => u (f (p, q)))
    (of fun p q => v (f (p, q))) _, ← e, ← e, w.1, transpose_mul, w784693 (h.w154094 _), J_transpose, w810138.w814766, h.w040329 τ t]
  rw [h.w040329 τ t] at j
  generalize v153280 ℝ b (π τ) = Y at *
  generalize v153280 ℝ b (_ *ᵥ u) = A
  generalize v153280 ℝ b (_ *ᵥ v) = B
  have w456038 := congrArg (fun X => (A * (X * B)).trace) j
  have w475049 := congrArg (fun X => (A * (B * X)).trace) j
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, j', neg_mul, mul_neg, neg_neg, trace_sub, trace_neg, trace_smul,
    smul_neg, smul_eq_mul, one_mul, mul_one] at w456038 w475049 ⊢
  linear_combination (-(g : ℝ) - 1) * (w456038 + w475049)

theorem w859880 {n x : ℕ} (P : w473129 n) (h : ∀ i j, |P⁻¹.1 i j| ≤ (x + 1 : ℕ)) : w421579 (n.factorial * (x + 1) ^ n + (x + 1)) P := fun i j => by
  have e : P⁻¹.1.adjugate = P⁻¹.1.det • P.1 := by
    rw [← Matrix.one_mul P⁻¹.1.adjugate, ← P.mul_inv, Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have d : |P⁻¹.1.det| = 1 := Int.isUnit_iff_abs_eq.1 ((isUnit_iff_isUnit_det _).1 P⁻¹.isUnit)
  have k := det_le (A := P⁻¹.1.updateRow j (Pi.single i 1)) (abv := AbsoluteValue.abs) (x := ((x + 1 : ℕ) : ℤ)) fun a b => by
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    · simp
    · simp; positivity
    · exact h a b
  rw [← adjugate_apply, e, Matrix.smul_apply, smul_eq_mul, AbsoluteValue.abs_apply, abs_mul, d, one_mul, Fintype.card_fin, nsmul_eq_mul] at k
  exact ⟨k.trans (by exact_mod_cast Nat.le_add_right _ _), (h i j).trans (by exact_mod_cast Nat.le_add_left _ _)⟩
theorem w410405 {n x y : ℕ} {P : w473129 n} (h : w421579 x P) (l : x ≤ y) : w421579 y P := fun i j =>
  (h i j).imp (·.trans (Nat.cast_le.2 l)) (·.trans (Nat.cast_le.2 l))
theorem w470245 {D D' E : w063846} (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) {x : ℕ} {A : w427199 D.n ℤ} {B : w427199 D'.n ℤ} (h : ∀ i j, |A i j| ≤ x)
    (h' : ∀ i j, |B i j| ≤ x) (i j) : |w234091.w283160 e A B i j| ≤ x := by
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [w234091.v747052.w327368]
  rcases i with i | i <;> rcases j with j | j
  exacts [h i j, Int.natCast_nonneg x, Int.natCast_nonneg x, h' i j]

theorem w807692 (a : w481439) (w057762 : w810138.N.w679189) (w085240 : w399838.K.w061500) : w644555 := by
  rintro g r ⟨D, w878712, E', _, π, e, s, p⟩ R hg ⟨s1, s2, w624511, w886459⟩ x m ⟨P, u, v⟩
  obtain ⟨b, rfl, h⟩ := w326895 s
  dsimp only at *
  have hR : w299695.w524132 R := s1.1
  have w669257 : 65536 ≤ R := hR
  obtain ⟨c₁, c1, c0, k₁⟩ := w810138.w614009 g (1 / w810138.N.v040221 g) (by unfold w810138.N.v040221; positivity) (E 1 R) (hR.E 1) (w299695.w718892 1 hg)
    (by rw [one_div, inv_inv]; exact Nat.cast_le.2 (w056784.S.w517979 hR hg))
  rw [w299695.w579519] at c1
  obtain ⟨P₁, w087246, w105579⟩ := w926610 a h c0
  have t := (w057762 g).2 _ m.2.1
  have A : ∀ {y}, y ≤ R → Le 0 (E 3 R) y := fun l => .v570375 (w299695.w718892 3 l)
  have n1 : Le 0 (E 3 R) 1 := .v952775
  have w570428 : Le 0 (E 3 R) 2 := .v952775
  have up : ∀ {k y}, Le k (E 3 R) y → k ≤ 99 → y ≤ E 9 R := fun l o => w299695.up (w299695.v791119 hR (l.mono o))
  have g1 : w421579 (E 9 R) P₁ := w410405 (w859880 (x := R) P₁ fun k i => by
    obtain ⟨p, q, o⟩ := w087246 k i
    obtain ⟨Q, w802905, w538570, w179563, w413218⟩ := w886459 i p q
    rw [w234091.w236753.w875959] at w413218
    have := (w085240 R (algebraMap ℚ ℂ (b i p q)) ⟨Q, w802905, w538570, w179563, (Polynomial.aeval_algebraMap_apply ℂ _ Q).trans
      ((congrArg _ w413218).trans (map_zero _))⟩).1
    rw [map_intCast, Complex.norm_intCast] at this
    rw [o]; exact_mod_cast this) (up (ad (v665522 (A s2.2.1.1).v576702 (w613781 (ad (A le_rfl) n1) (A s2.2.1.1))) (ad (A le_rfl) n1)) (by norm_num))
  have g2 := w410405 u (w299695.w633640 9 R)
  have cg : Le 2 (E 3 R) (Fintype.card (w613553 g × w613553 g)) := (v665522 (ad (A hg) (A hg)) (ad (A hg) (A hg))).v558824 (by simp)
  have ce : Le 1 (E 3 R) (Fintype.card (Fin w878712.n ⊕ Fin D.n)) := (ad (A s2.2.1.1) (A s1.2.1.1)).v558824 (by simp)
  have nu := up (v665522 (v665522 (w613781 (Le.v570375 (j := 0) le_rfl) w570428) (v665522 (ad (v665522 w570428 (A hg)) w570428) (ad (w613781 cg w570428) n1))) (ad (w613781 ce w570428) n1)) (by norm_num)
  have w166225 := w299695.w633640 3 R
  have k := fun c c0 => w865416 a.G.f.w032616 p (c := c) c0 P₁ P ⟨w234091.w283160 e P₁.1 P.1, w234091.w283160 e P₁⁻¹.1 P⁻¹.1,
    by rw [w234091.v747052.w832040, P₁.mul_inv, P.mul_inv, w234091.v747052.w391132], by rw [w234091.v747052.w832040, P₁.inv_mul, P.inv_mul, w234091.v747052.w391132]⟩ (π (w228282.v918804 x.1)) x.2 rfl
  replace w105579 := w105579 _ t.1 (k₁ _ t).1
  have w497427 := w299695.w633640 9 R
  generalize E 3 R = Q at *
  generalize E 9 R = Q' at *
  generalize Fintype.card (w613553 g × w613553 g) = y at *
  generalize Fintype.card (Fin w878712.n ⊕ Fin D.n) = z at *
  have w828684 : (0 : ℝ) < Q := Nat.cast_pos.2 (by omega)
  have w413276 : (0 : ℝ) < Q' := Nat.cast_pos.2 (by omega)
  have c2 : (0 : ℝ) < 1 / (Q ^ 2 * ((2 * g + 2) * (y ^ 2 + 1))) := by positivity
  refine ⟨_, fun i j => ⟨w470245 e (fun i j => (g1 i j).1) (fun i j => (g2 i j).1) i j, w470245 e (fun i j => (g1 i j).2) (fun i j => (g2 i j).2) i j⟩,
    w506890 a (by positivity) ?_ (k _ c2 (w506890 a c2 ?_ w105579) (w506890 a c2 ?_ v))⟩
  · rw [one_mul, div_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast nu)
  · rw [← div_div, one_div, ← inv_pow]
    gcongr
    exact inv_le_of_inv_le₀ c0 c1
  · refine one_div_le_one_div_of_le (Nat.cast_pos.2 (by omega)) ?_
    exact_mod_cast w166225.trans ((Nat.le_self_pow two_ne_zero Q).trans (Nat.le_mul_of_pos_right _ (by positivity)))
end w837530.v593690

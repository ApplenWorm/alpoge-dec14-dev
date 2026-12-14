import P.M58596
import P.M57893
import P.M99357

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w566471
open Matrix Module w581521.L w581521.w063846
open w810138 (w478944)

theorem w379915 {p x y : ℝ} (hp : 2 ≤ p) {a b : ℕ} (hx : x ≤ p ^ a) (hy : y ≤ p ^ b) :
    x + y ≤ p ^ (a + b + 1) := by
  have h1 : p ^ a ≤ p ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : p ^ b ≤ p ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : 0 < p ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem w145824 {p x : ℝ} (h : 0 ≤ x) {a : ℕ} (hx : x ≤ p ^ a) (c : ℕ) : x ^ c ≤ p ^ (a * c) :=
  (pow_le_pow_left₀ h hx c).trans_eq (pow_mul p a c).symm

open IntermediateField in
theorem w397363 {κ : Type} {ζ : ℂ} (hζ : IsAlgebraic ℚ ζ) : ∃ e : ℕ, ∀ d (x : κ → ℂ), w810138.F.w047238 ⊥ d x → 0 < d ∧
    ∃ k : IntermediateField ℚ ℂ, FiniteDimensional ℚ k ∧ ζ ∈ k ∧ (∀ i j, x i / x j ∈ k) ∧ finrank ℚ k ≤ e * d := by
  refine ⟨finrank ℚ ℚ⟮ζ⟯, fun d x ⟨L, fL, w444354, hL⟩ => ⟨Module.finrank_pos.trans_le w444354, ?_⟩⟩
  let k : IntermediateField ℚ ℂ := L.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q
  have e : finrank ℚ k = finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  have : FiniteDimensional ℚ k := Module.finite_of_finrank_pos (e ▸ Module.finrank_pos)
  have := adjoin.finiteDimensional hζ.isIntegral
  exact ⟨ℚ⟮ζ⟯ ⊔ k, inferInstance, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
    fun i j => le_sup_right (b := k) (hL j i), (finrank_sup_le _ _).trans (Nat.mul_le_mul le_rfl (e ▸ w444354))⟩

theorem w845540 : w056016 := by
  intro w029795 t0 w874698 S w596958 ht lt D
  obtain ⟨c₁, w596958⟩ := w596958 D
  obtain ⟨c₂, lt⟩ := lt D
  obtain ⟨c₃, ht⟩ := ht D
  replace w874698 := (w874698 D).2
  have key : ∀ r : ℕ, ∃ b : ℕ, ∀ y k, (S.C D).w231743 k y → finrank ℚ (D.v804134 y) < r →
      ∃ N, D.w632472 y N ∧ N ≤ (finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, ih⟩ := ih
      obtain ⟨b', hb⟩ := w029795.2 ((1 + c₃ + 1 + 1 + 1) * c₁ +
        (c₃ + (1 + (c₃ + 1 + 1) * c₂ + 1 + 1) * b + 1 + 1 + 1) * c₂)
      refine ⟨b', fun y k hk hr => ?_⟩
      have e := (w874698 y hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht y k _ hk hN
      have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (finrank ℚ k : ℝ) ≤ (finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨U, X, n0, w109547, nm, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := w596958 y k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((w145824 (by positivity)
          (w379915 p2 (w379915 p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨y₁, k₁, i₁, d₁, r₁, up⟩ := lt y k U X hk w109547 nm n0 nd
        obtain ⟨N₁, c1, w747348⟩ := ih y₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (c₃ + 1 + 1) * c₂) := by
          refine (show _ ≤ (finrank ℚ k : ℝ) * (X + 2) ^ c₂ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (w145824 (by positivity) (w379915 p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast w747348).trans
          (w145824 (by positivity) (w379915 p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ c₂ by exact_mod_cast hN').trans ((w145824 (by positivity)
          (w379915 p2 (w379915 p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, key⟩ := key (finrank ℚ (w295602 D.n ℚ) + 1)
  obtain ⟨B, hζ⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨e, fl⟩ := w397363 (κ := Fin ((S.C D).r 3)) hζ
  refine ⟨(e + 2) ^ b, b, fun d y hy hd => ?_⟩
  obtain ⟨d0, k, w456038, w475049, w303567, w614456⟩ := fl d _ hd
  obtain ⟨N, cN, hN⟩ := key y k ⟨hy, w456038, w475049, w303567⟩ (Nat.lt_succ_of_le (Submodule.finrank_le (D.v804134 y)))
  refine ⟨N, hN.trans ?_, (((t0 D 3 _ _ _ three_pos dvd_rfl B rfl).2 y hy).2.2 N).2 ((w874698 y hy).2 N cN).2⟩
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b

theorem v728609 {X A B C κ s : ℕ} (h : s ≤ (X + B * (A * X ^ 2) ^ 2 + 2) ^ κ) :
    C * s ≤ (X + 2) ^ (C + (B * A ^ 2 + 4 + 1) * κ) := by
  have k : ∀ n : ℕ, n < (X + 2) ^ n := fun n => Nat.lt_pow_self (by omega)
  rw [pow_add, pow_mul]
  refine Nat.mul_le_mul (k C).le (h.trans (Nat.pow_le_pow_left ?_ κ))
  have h1 : B * (A * X ^ 2) ^ 2 ≤ (X + 2) ^ (B * A ^ 2 + 4) := by
    rw [pow_add, show B * (A * X ^ 2) ^ 2 = B * A ^ 2 * X ^ 4 by ring]
    exact Nat.mul_le_mul (k _).le (Nat.pow_le_pow_left (by omega) 4)
  have h2 : X + 2 ≤ (X + 2) ^ (B * A ^ 2 + 4) := Nat.le_self_pow (by omega) _
  rw [pow_succ (X + 2)]
  nlinarith

theorem w547074 {n : ℕ} (a b : w295602 n ℤ) {s : ℤ} (h : ∀ i, |a i| ≤ s) : |a ⬝ᵥ b| ≤ s * ∑ i, |b i| := by
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)))

theorem w837111 (D : w063846) (t : w295602 D.n ℤ) : ∃ B : ℕ, ∀ (v : w427199 D.n ℤ) (s : ℕ), (∀ i j, |v i j| ≤ s) →
    |v027078 D (v *ᵥ t) (v *ᵥ t)| ≤ (B * s ^ 2 : ℕ) := by
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t i))
  obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ =>
    Finset.sum_nonneg (s := .univ) fun j _ => abs_nonneg (w825663 D.L ℤ i j))
  refine ⟨T ^ 2 * K, fun v s h => ?_⟩
  have a : ∀ i, |(v *ᵥ t) i| ≤ s * T := fun i => hT ▸ w547074 (v i) t (h i)
  generalize v *ᵥ t = w at a
  have b : ∑ i, |(w825663 D.L ℤ *ᵥ w) i| ≤ s * T * K := by
    rw [← hK, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (congrArg abs (dotProduct_comm _ w)).trans_le (w547074 w _ a)
  refine (w547074 w _ a).trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_)
  push_cast
  ring

theorem w374750 : w270490 := by
  classical
  intro re w222901 lv w599009 m0 pt t1 t2 w823203 w748634 w874698 w673434 S D
  obtain ⟨c, PP, c0, re⟩ := re D
  choose C w222901 using fun P => w222901 D P c c0
  choose κ w823203 using fun P P' => w823203 D P P' c c0
  obtain ⟨t, pt⟩ := pt D
  obtain ⟨B, hB⟩ := w837111 D t
  obtain ⟨κ', w673434⟩ := w673434 D
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ P ∈ PP, C P ≤ A := ⟨PP.sup fun P => ⌈C P⌉₊, fun P h =>
    Nat.ceil_le.1 (Finset.le_sup (f := fun P => ⌈C P⌉₊) h)⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ P ∈ PP, ∀ P' ∈ PP, κ P P' ≤ K := ⟨PP.sup fun P => PP.sup (κ P), fun P h P' h' =>
    (Finset.le_sup h').trans (Finset.le_sup (f := fun P => PP.sup (κ P)) h)⟩
  refine ⟨PP.card + (B * A ^ 2 + 4 + 1) * K + κ', fun y₀ k U₀ X hk₀ w634972 w797214 w113656 w590193 => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y₀ hk₀.1
  have w109143 := (((lv D 3).1 γ).1 hγ).1
  have hk := (w748634 D _ k y₀ hk₀).1 γ hγ
  obtain ⟨-, -, -, cm, w109547⟩ := w599009 D D _ U₀ y₀ ((lv D 3).2 γ w109143) w634972.1
  rw [v286093.w555126] at cm w109547
  replace w109547 := w109547 w634972
  have de := v286093.w497516 w109143 w590193
  have le : U₀.map (w430843 γ).mulVecLin ≤ D.v804134 (v089970 γ y₀) := (Submodule.map_mono w797214).trans cm.ge
  have w357546 : finrank ℚ (D.v804134 (v089970 γ y₀)) ≤ finrank ℚ (D.v804134 y₀) := cm ▸ Submodule.finrank_map_le _ _
  have ne : U₀.map (w430843 γ).mulVecLin ≠ ⊥ := fun e => w113656 (le_bot_iff.1 fun a ha => by
    have z : w656176 ℚ γ *ᵥ a = 0 := e.le ⟨a, ha, rfl⟩
    rw [← one_mulVec a, ← (w619373 γ).2, ← mulVec_mulVec, z, mulVec_zero]
    exact zero_mem _)
  have back : ∀ N, D.w632472 (v089970 γ y₀) N → D.w632472 y₀ N := fun N h => by
    have := (((w874698 D).2 _ hr.1).2 N h).1 γ⁻¹ (inv_mem hγ)
    rwa [← v286093.w963817, inv_mul_cancel, v286093.v834731] at this
  generalize U₀.map (w430843 γ).mulVecLin = U at w109547 de le ne
  clear cm
  generalize v089970 γ y₀ = y at hr hk w109547 le w357546 back
  obtain ⟨v, w573381, w165243⟩ := w222901 P U y X hr w109547.1 de
  obtain ⟨y₁, w, w524655⟩ := t1 D t U y X v pt w109547.1 ⟨de.1, w165243⟩
  choose Q w430135 hQ using fun P' => w823203 P P' y U X (B * (A * X ^ 2) ^ 2) hr w109547 de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast (w573381 p q).trans (mul_le_mul_of_nonneg_right (hA P hP) (by positivity))
  obtain ⟨k₁, i₁, d₁⟩ := (w748634 D _ k y hk).2.2 y₁ (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, mk⟩ := (w748634 D _ k y hk).2.1 σ hσ
    obtain ⟨t', x, u', a1, a2, a3, w560602⟩ := t2 D _ σ y u U _ y₁ mk w109547 w w524655
    obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
    exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' t' x a1 δ hδ a3 (w560602 ▸ tr) r'⟩, _,
      ((m0 D (w964141 (S.C D)) σ y₁ x u' a2).2.2.1 δ hδ).1⟩
  have cd : (PP.biUnion Q).card ≤ PP.card * (X + B * (A * X ^ 2) ^ 2 + 2) ^ K := Finset.card_biUnion_le_card_mul _ _ _
    fun P' h => (w430135 P').trans (Nat.pow_le_pow_right (by omega) (hK P hP P' h))
  refine ⟨y₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ (cd.trans ((v728609 le_rfl).trans
    (Nat.pow_le_pow_right (by omega) (by omega))))),
      (Submodule.finrank_lt_finrank_of_lt ((w874698 D).1 U _ y y₁ w109547 le ne w w524655)).trans_le w357546, fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := w673434 U y y₁ X N₁ w109547.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

end w581521.w234091.w566471

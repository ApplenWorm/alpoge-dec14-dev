import P.M96394

set_option autoImplicit false
noncomputable section
namespace w810138.w645496
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w258983 {P Q : ℕ → Prop} (p : w143928 P) (q : w143928 Q) : w143928 fun M => P M ∧ Q M := by
  obtain ⟨a, ha, p⟩ := p
  obtain ⟨b, hb, q⟩ := q
  exact ⟨a * b, by positivity, fun M h d =>
    ⟨p M h ((dvd_mul_right a b).trans d), q M h ((dvd_mul_left b a).trans d)⟩⟩

theorem w188696 {P Q : ℕ → Prop} (p : w143928 P) (h : ∀ M, 0 < M → P M → Q M) : w143928 Q :=
  p.imp fun _ p => ⟨p.1, fun M a b => h M a (p.2 M a b)⟩

theorem w379915 {p x y : ℝ} (hp : 2 ≤ p) {a b : ℕ} (hx : x ≤ p ^ a) (hy : y ≤ p ^ b) :
    x + y ≤ p ^ (a + b + 1) := by
  have h1 : p ^ a ≤ p ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : p ^ b ≤ p ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : 0 < p ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem w145824 {p x : ℝ} (h : 0 ≤ x) {a : ℕ} (hx : x ≤ p ^ a) (c : ℕ) : x ^ c ≤ p ^ (a * c) :=
  (pow_le_pow_left₀ h hx c).trans_eq (pow_mul p a c).symm

theorem w845540 : w213610 := by
  intro w002667 w029795 w596958 lt ht g
  refine w188696 (w258983 (w596958 g) (w258983 (lt g) (ht g))) ?_
  rintro M hM ⟨⟨c₁, w596958⟩, ⟨c₂, lt⟩, c₃, ht⟩
  have key : ∀ r : ℕ, ∃ b : ℕ, ∀ (τ : w300491 g) k, w231743 M k τ → Module.finrank ℚ (v804134 τ) < r →
      ∃ N, w632472 τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, ih⟩ := ih
      obtain ⟨b', hb⟩ := w029795.2 ((1 + c₃ + 1 + 1 + 1) * c₁ +
        (c₃ + (1 + (c₃ + 1 + 1) * c₂ + 1 + 1) * b + 1 + 1 + 1) * c₂)
      refine ⟨b', fun τ k hk hr => ?_⟩
      have e := (w002667 g τ hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht τ k _ hk hN
      have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨𝔫, X, n0, w951349, nm, nn, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := w596958 τ k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((w145824 (by positivity)
          (w379915 p2 (w379915 p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨τ₁, k₁, i₁, d₁, r₁, up⟩ := lt τ k 𝔫 X hk ((w002667 g τ hk.1).2.2.2.2 𝔫 w951349 nm nn) nm n0 nd
        obtain ⟨N₁, c1, w747348⟩ := ih τ₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (Module.finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (c₃ + 1 + 1) * c₂) := by
          refine (show _ ≤ (Module.finrank ℚ k : ℝ) * (X + 2) ^ c₂ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (w145824 (by positivity) (w379915 p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (Module.finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast w747348).trans
          (w145824 (by positivity) (w379915 p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ c₂ by exact_mod_cast hN').trans ((w145824 (by positivity)
          (w379915 p2 (w379915 p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, key⟩ := key (Module.finrank ℚ (v460876 g ℚ) + 1)
  refine ⟨(8 * M ^ 2 + 2) ^ b, b, fun d τ hτ hd => ?_⟩
  obtain ⟨d0, k, hk, w614456⟩ := w029795.1 g M d τ hM hτ hd
  obtain ⟨N, ⟨𝔥, a, D⟩, hN⟩ := key τ k hk (Nat.lt_succ_of_le (Submodule.finrank_le (v804134 τ).toSubmodule))
  refine ⟨𝔥, N, a.1, (w002667 g τ hτ).2.1 𝔥 a, D, hN.trans ?_⟩
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b

theorem w973586 {g : ℕ} (γ : w467740 g) : v886128 γ⁻¹.1 * v886128 γ.1 = 1 :=
  ((Int.castRingHom ℚ).mapMatrix.map_mul _ _).symm.trans (by
    rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, map_one])

theorem w303234 (w079641 : v972529) {g : ℕ} (γ : w467740 g) {τ : w300491 g} (h : τ ∈ w499241 g) : v089970 γ⁻¹.1 (v089970 γ.1 τ) = τ := by
  obtain ⟨l1, w079641, w166225, w285968⟩ := w079641 g
  rw [l1, l1, ← ((w285968 _ (w079641 γ).1).2 τ h).2.2 _ (w079641 γ⁻¹).1, w973586, (w166225 τ).1]

theorem w118667 {m : ℕ} (m0 : 0 < m) : ex (1 / (8 * ((4 * m : ℕ) : ℂ) ^ 2)) ^ (2 * (4 * m) ^ 2) = I := by
  have : (m : ℂ) ≠ 0 := by exact_mod_cast m0.ne'
  rw [ex, ← exp_nat_mul]
  convert exp_pi_div_two_mul_I using 2
  push_cast
  field_simp
  ring

theorem w919265 : w860021 := by
  intro base red w079641 w924829 w485162 w307556 d2 d0 d3 w574061 g1 g2 w731638 w969539 w120277 w002667 w817409 g
  obtain ⟨c, c0, red⟩ := red g
  refine w188696 (w258983 (base g c c0) (g1 g)) ?_
  rintro M hM ⟨⟨⟨m, rfl⟩, 𝒯, B⟩, g1⟩
  obtain ⟨C, w120277⟩ := w120277 g _ c 𝒯 B c0
  obtain ⟨κ, w817409⟩ := w817409 g c c0
  obtain ⟨a, w574061⟩ := w574061 (w613553 g)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|C| + (g + Fintype.card (w613553 g))) (one_lt_two (α := ℝ))
  suffices h : ∀ (τ : w300491 g) k η, v354052 c τ → w231743 (4 * m) k τ → v489348 (4 * m) k τ η → ∃ N, w632472 τ N ∧
      (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ (((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ) by
    refine ⟨((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ, fun τ k η hk hh => ?_⟩
    obtain ⟨γ, hγ⟩ := red τ hk.1
    have t := (w969539 g γ τ).2 _ c 𝒯 k B hM hk
    obtain ⟨N, cN, hN⟩ := h _ k η hγ t.1 (t.2 η hh)
    exact ⟨N, w303234 w079641 γ hk.1 ▸ (w969539 g γ⁻¹ _).1 N cN, hN⟩
  intro τ k η hr hk hh
  have w513829 := w120277 τ k η hr hk hh
  obtain ⟨w512593, s, s0, hs⟩ := hh
  obtain ⟨𝔩, hl⟩ := (w002667 g τ hk.1).2.2.1
  obtain ⟨q, hq⟩ := (w924829 g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨T, val⟩ := (w307556 g).2 τ hk.1
  have := hk.2.1
  have m0 : 0 < m := by omega
  have hI : I ∈ k := w118667 m0 ▸ pow_mem hk.2.2.1 _
  have D := d3 _ _ _ _ g k η ((d0 _ _ _ _ s s0).1 T) ((d0 _ _ (-w040329 τ) _ s s0).2.1 g (d2 g τ hk.1)) hI w512593 (fun c => by
    have : (s • w309952 τ) (w230523.w755921 c) = s * w814753 (4 * m) τ fun i => ⟨c i * (2 * m), by
        have := (c i).2
        nlinarith⟩ := by
      rw [w814753, ← val, Pi.smul_apply, smul_eq_mul]
      congr 2
      ext i
      have : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
      simp only [w230523.w755921]
      push_cast
      field_simp
      ring
    rw [this]
    exact hs _)
  have t0 : (2 : ℂ) ^ g ≠ 0 := pow_ne_zero _ two_ne_zero
  have w761428 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η + 1 := by positivity
  obtain ⟨S, N, hN, bN⟩ := w574061 _ _ _ k _ (|C| * ((Module.finrank ℚ k + 1) * η + 1)) 𝔩 q
    ((d0 _ _ _ _ _ t0).1 ((d0 _ _ _ _ s s0).1 T)) D (w307556 g).1 (by positivity)
    (fun i j => by
      rw [Matrix.neg_apply, abs_neg]
      exact (w513829 i j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) x0))
    (fun A hA => ((w485162 g 𝔩 τ).2 hl.1).2.1 A hA)
    (fun x hx 𝔪 h => sInf_le (s := {𝔥 : Lie g | w040329 τ ∈ w398963 𝔥}) (neg_mem_iff.1 h) (hl.2.1 hx)) hq
    ((d0 _ _ (-w040329 τ) _ _ t0).2.2 _ _ ((d0 _ _ (-w040329 τ) _ s s0).2.2 _ _ fun σ hσ N w314287 => by
      obtain ⟨u, mk, h4⟩ := g1 τ k σ hk hσ
      have w269440 : (N : ℤ) ∣ ((2 * N ^ 2 : ℕ) : ℤ) := ⟨2 * N, by push_cast; ring⟩
      refine ⟨_, (w731638 g σ τ u N mk w314287).1, fun ψ h i j => w269440.trans (g2 g σ τ u mk h4 _ (by positivity) ψ h i j),
        fun x hx => ?_⟩
      exact ((w731638 g σ τ u _ mk (by positivity)).2 𝔩 hl x hx).imp fun y h => ⟨h.1, fun i j => w269440.trans (h.2 i j)⟩))
  obtain ⟨N', cN, hN'⟩ := w817409 𝔩 τ N _ hr hl hN bN S
  refine ⟨N', cN, hN'.trans ?_⟩
  have p2 : 2 ≤ Module.finrank ℚ k + η + 2 := by linarith
  have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have w855738 : η ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have w322294 : (Module.finrank ℚ k + 1) * η + 1 ≤ (Module.finrank ℚ k + η + 2) ^ 2 := by nlinarith
  generalize Module.finrank ℚ k + η + 2 = p at p2 pd w855738 w322294 ⊢
  have p1 : 2 ≤ p ^ 1 := by simpa
  have w153357 : (2 : ℝ) ^ n ≤ p ^ n := pow_le_pow_left₀ (by norm_num) p2 n
  have w586492 : (0 : ℝ) ≤ g + Fintype.card (w613553 g) := by positivity
  refine w145824 (by positivity) (w379915 p2 (w145824 (by positivity) (w379915 p2 (w379915 p2
    (w379915 p2 pd ?_) ?_) p1) _) p1) _
  · rw [add_assoc]
    exact w379915 p2 w855738 (by linarith [abs_nonneg C])
  · rw [pow_add]
    exact mul_le_mul (by linarith) w322294 x0 (by positivity)

theorem w422131 {κ : Type} [Fintype κ] {f : κ → ℤ} {b : ℤ} (h : ∀ i, |f i| ≤ b) :
    |∑ i, f i| ≤ Fintype.card κ * b :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ b fun q _ => h q).trans_eq (by simp))

theorem w679518 {g : ℕ} (v : w662671 g ℤ) {b : ℤ} (w573381 : ∀ p q, |v p q| ≤ b) :
    |(v987712 v (J (Fin g) ℤ) * v987712 v (J (Fin g) ℤ)).trace| ≤ Fintype.card (w613553 g) ^ 6 * b ^ 2 := by
  have w513829 : ∀ i j, |J (Fin g) ℤ i j| ≤ 1 := by
    rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp
  have ht : ∀ i j, |v987712 v (J (Fin g) ℤ) i j| ≤ Fintype.card (w613553 g × w613553 g) * b := fun i j => by
    rw [v987712, of_apply]
    refine w422131 fun q => ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (w513829 _ _)).trans (w573381 _ _)
  generalize v987712 v (J (Fin g) ℤ) = t at ht
  simp only [Matrix.trace, diag_apply, mul_apply]
  refine (w422131 fun i => w422131 (b := (Fintype.card (w613553 g × w613553 g) * b) ^ 2) fun j => ?_).trans_eq ?_
  · rw [abs_mul, sq]
    exact mul_le_mul (ht i j) (ht j i) (abs_nonneg _) ((abs_nonneg _).trans (ht i j))
  · rw [Fintype.card_prod]
    push_cast
    ring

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

theorem w374750 : w270490 := by
  intro base red w079641 w599009 w697152 g1 w969539 t1 t2 w823203 w748634 w874698 w673434 g
  obtain ⟨c, c0, red⟩ := red g
  refine w188696 (w258983 (base g c c0) (g1 g)) ?_
  rintro M hM ⟨⟨-, 𝒯, B⟩, g1⟩
  obtain ⟨C, w697152⟩ := w697152 g c c0
  obtain ⟨A, hA⟩ := exists_nat_ge C
  obtain ⟨κ, w823203⟩ := w823203 g c c0
  obtain ⟨C₄, w748634⟩ := w748634 g M c 𝒯 B hM
  obtain ⟨κ', w673434⟩ := w673434 g
  refine ⟨C₄ + (Fintype.card (w613553 g) ^ 6 * A ^ 2 + 4 + 1) * κ + κ', fun τ₀ k w270203 X hk₀ w634972 w797214 w113656 w590193 => ?_⟩
  obtain ⟨γ, hr⟩ := red τ₀ hk₀.1
  have hk := ((w969539 g γ τ₀).2 M c 𝒯 k B hM hk₀).1
  obtain ⟨e1, e2, w694113⟩ := w599009 g _ ((w079641 g).2.1 γ).1
  obtain ⟨𝔫, w391106⟩ := e1 w270203
  have cm := (e2 τ₀ hk₀.1).1
  have w109547 := ((w694113 _ _ w391106).2.2 τ₀ hk₀.1).2.1 w634972
  have de := (w694113 _ _ w391106).2.1 γ rfl X w590193
  have w357546 := (w694113 _ _ cm).1
  have fn := (w694113 _ _ w391106).1
  rw [← (w079641 g).1] at cm w109547 w357546
  have back := fun N h => w303234 w079641 γ hk₀.1 ▸ (w969539 g γ⁻¹ (v089970 γ.1 τ₀)).1 N h
  have w136914 : v886128 γ.1 * v886128 γ⁻¹.1 = 1 := mul_eq_one_comm.1 (w973586 γ)
  have le : 𝔫 ≤ v804134 (v089970 γ.1 τ₀) := fun Y hY => by
    have e : v886128 γ.1 * (v886128 γ⁻¹.1 * Y * v886128 γ.1) * (v886128 γ.1)⁻¹ = Y := by
      rw [inv_eq_right_inv w136914, ← mul_assoc, ← mul_assoc, w136914, one_mul, mul_assoc, w136914, mul_one]
    exact e ▸ (cm _).1 (w797214 ((w391106 _).2 (e.symm ▸ hY)))
  have ne : 𝔫 ≠ ⊥ := by
    rintro rfl
    refine w113656 (LieSubalgebra.toSubmodule_injective (Submodule.finrank_eq_zero.1 (fn.symm.trans ?_)))
    exact finrank_bot ℚ (v460876 g ℚ)
  generalize v089970 γ.1 τ₀ = τ at *
  obtain ⟨v, w573381, w165243⟩ := w697152 𝔫 τ X hr w109547.1 de
  obtain ⟨τ₁, w, w524655⟩ := t1 g 𝔫 τ X _ w109547.1 de.1 (w165243 _).1 (w165243 _).2
  obtain ⟨S, cS, hS⟩ := w823203 τ X (Fintype.card (w613553 g) ^ 6 * (A * X ^ 2) ^ 2) hr
  have tr := w679518 v (b := A * X ^ 2) fun p q => by
    exact_mod_cast (w573381 p q).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  obtain ⟨k₁, i₁, d₁⟩ := w748634 τ₁ k S hk.2.1 hk.2.2.1 fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk hσ
    obtain ⟨w557982, t', τ', u', a1, a2, a3, w560602, w531508, w142267⟩ := t2 g σ τ τ₁ u 𝔫 _ X mk w109547 de w w524655
    obtain ⟨δ, hδ⟩ := red τ' w560602.tgt
    exact ⟨τ', u', δ, w560602, hS w557982 t' τ' δ a1 a2 a3 w531508 (by rw [w142267]; exact_mod_cast tr) hδ⟩
  refine ⟨τ₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ ((v728609 cS).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))), w357546 ▸ Submodule.finrank_lt_finrank_of_lt
      (s := (v804134 τ₁).toSubmodule) (t := (v804134 τ).toSubmodule) (w874698 g 𝔫 _ τ τ₁ w109547 le ne w w524655), fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := w673434 𝔫 τ τ₁ X N₁ w109547.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

end w810138.w645496

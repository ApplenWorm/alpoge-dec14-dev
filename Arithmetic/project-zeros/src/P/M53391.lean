module

public import P.M91504
public import P.M99929
public import P.M01237
public import P.M13864
public import P.M49432
public import P.M86260
public import P.M66125
public import P.M30266
public import P.M51694
public import P.M66078
public import P.M24349
public import P.M90611
public import P.M23469
public import P.M09036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w275546 {K Z T : ℝ} {k n₀ M k₀ : ℕ} (hK : K ≤ n₀) (hK1 : 1 ≤ K) (w512847 : 2 ≤ Z)
    (hk₀ : k₀ = 8 * (k + n₀ + M * n₀) + 1) (hT : Z ^ k₀ ≤ T) :
    K * (Z ^ M) ^ K * ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8) ≤ (Z ^ k)⁻¹ := by
  set B := k + n₀ + M * n₀ with hB
  have w019127 : 0 < Z := by linarith
  have w081952 : 1 ≤ Z := by linarith
  have w579332 : 0 < Z ^ k₀ := pow_pos w019127 _
  have hs : (Z ^ k₀)⁻¹ + T⁻¹ ≤ ((Z ^ B) ^ 8)⁻¹ := by
    have h1 : T⁻¹ ≤ (Z ^ k₀)⁻¹ := inv_anti₀ w579332 hT
    have h2 : 2 * (Z ^ B) ^ 8 ≤ Z ^ k₀ := by
      rw [hk₀, ← pow_mul, pow_succ, mul_comm B 8]
      exact by nlinarith [pow_pos w019127 (8 * B)]
    have h3 : 0 < (Z ^ B) ^ 8 := by positivity
    calc (Z ^ k₀)⁻¹ + T⁻¹ ≤ 2 * (Z ^ k₀)⁻¹ := by linarith
      _ ≤ ((Z ^ B) ^ 8)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_iff₀ w579332, inv_mul_eq_div, le_div_iff₀ h3]; linarith
  have hs0 : 0 ≤ (Z ^ k₀)⁻¹ + T⁻¹ := by
    have : 0 < T := lt_of_lt_of_le w579332 hT
    positivity
  have w432456 : ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8) ≤ (Z ^ B)⁻¹ := by
    calc ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8) ≤ (((Z ^ B)⁻¹) ^ 8) ^ ((1 : ℝ) / 8) := by
          rw [inv_pow]; exact Real.rpow_le_rpow hs0 hs (by norm_num)
      _ = (Z ^ B)⁻¹ := by
          rw [show ((1 : ℝ) / 8) = ((8 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  have w911907 : K ≤ Z ^ n₀ := by
    have h1 : (n₀ : ℝ) ≤ 2 ^ n₀ := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h2 : (2 : ℝ) ^ n₀ ≤ Z ^ n₀ := pow_le_pow_left₀ (by norm_num) w512847 _
    linarith
  have w032197 : (Z ^ M) ^ K ≤ Z ^ (M * n₀) := by
    calc (Z ^ M) ^ K ≤ (Z ^ M) ^ (n₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ w081952) hK
      _ = Z ^ (M * n₀) := by rw [Real.rpow_natCast, ← pow_mul]
  have hK0 : 0 ≤ K := by linarith
  have w015279 : 0 ≤ (Z ^ M) ^ K := Real.rpow_nonneg (by positivity) _
  calc K * (Z ^ M) ^ K * ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8)
      ≤ Z ^ n₀ * Z ^ (M * n₀) * (Z ^ B)⁻¹ := by
        apply mul_le_mul (mul_le_mul w911907 w032197 w015279 (by positivity)) w432456 (Real.rpow_nonneg hs0 _) (by positivity)
    _ = (Z ^ k)⁻¹ := by
        rw [hB, pow_add, pow_add]
        field_simp

set_option maxHeartbeats 800000 in
open Classical in
theorem w089007 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → w263970 L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, w131897 → w778835 E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.v524605 m r₁ F → E.v524605 m r₂ F' → E.w431501 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.v886155 m (r₁ + r₂) Q →
      E.v886155 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.v886155 m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, w668408 E.w E.sc m (q z)) → E.w295295 X → j₁ < E.w646443 → j₂ < E.w646443 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
      E.w039934 F F' t q X ≤
        E.w039934 F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨K, hK1, hK⟩ := v705012.v746408 (L := L)
  obtain ⟨w229224, hR⟩ := w542054 hH κ
  obtain ⟨w591178, hC⟩ := w003611 (L := L)
  obtain ⟨w809109, hL⟩ := w611853.v005872 hH κ
  obtain ⟨w335936, hM⟩ := w611853.w727026 hH κ
  obtain ⟨cS, hS⟩ := w611853.w629546 hH κ (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1)
  obtain ⟨w593578, hP⟩ := w611853.w550928 hH κ (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1)
  obtain ⟨cN, hN⟩ := w611853.w297015 hH κ (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1)
  refine ⟨w229224 + w591178 + w809109 + w335936 + cS + w593578 + cN + (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1) + 10 * (2 * κ + 8),
    fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 w677183 hmn hr hF hF' w146135 hxy htx w722735 hle hQ hS1
    hS2 w224482 w255491 hqz w223311 w513829 hj₁ hj₂ hFi w504469 w441061
  set n₀ := ⌈K⌉₊ with hn₀
  set M := 2 * κ + 8 with hM'
  set k₀ := 8 * (k + n₀ + M * n₀) + 1 with hk₀
  have w034648 : ∀ c' : ℕ, c' ≤ w229224 + w591178 + w809109 + w335936 + cS + w593578 + cN + k₀ + 10 * M → E.v364617 c' := fun _ h => hE.mono h
  have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) hZ2
  have w019127 : (0 : ℝ) < E.Z := by linarith
  obtain ⟨C, _, _, c₀, v₁, ul, w355501, w781481, w633204, w364377, hinj, w376249, hneg, w444464, w115161⟩ :=
    hC E (w034648 w591178 (by omega)) τ τ' w441061
  have hi : i + 1 ≤ r₁ := by have h := (hle x).1; rw [htx] at h; exact h
  have hj : j + 1 ≤ r₂ := by have h := (hle x).2; rw [htx] at h; exact h
  have hbF : ∀ n, n ≤ r₁ → ∀ σ j', F n σ j' ≤ m := fun n hn σ j' => hF.2.2 n hn σ j'
  have w570967 : ∀ n, n ≤ r₂ → ∀ σ j', F' n σ j' ≤ m := fun n hn σ j' => hF'.2.2 n hn σ j'
  have w604799 : ∀ (f : w263970 L) (z : ι), (∀ σ j', f σ j' ≤ m) → E.w323743 m (E.v500975 f) (q z) :=
    fun f z hf => E.w813709 f hf hm1 hmn w677183 (w223311 z)
  have w676064 : E.v886155 m 0 Q := by
    obtain ⟨h1, h2, h3⟩ := hS1
    refine ⟨h1, le_trans ?_ h2, h3⟩
    have : 0 < E.P := E.p.1.P.prop.pos
    simp only [pow_zero, one_mul]
    exact Nat.le_mul_of_pos_left _ (pow_pos this _)
  obtain ⟨D, hDX, w060523, w404416, w655432, w791596, w512329, w797468, w096345, w394452, w331258, hDF, w491521, w530491, w148621, w387576, w407609⟩ :=
    hR E (w034648 w229224 (by omega)) m i F (fun z => E.v500975 (F (t z).1)) x y Q q X τ j₁ C c₀ ul ∅ hcard hm1 w677183 hmn hxy
      hj₁ hFi (hbF (i + 1) hi) (by simp only [htx]) (by simp only [w722735]) hQ w255491 hqz w676064
      (fun z => w604799 _ z (hbF _ (hle z).1)) (by simp only [w722735]; exact w604799 _ x (hbF i (by omega)))
      (by simp only [htx]; exact w604799 _ y (hbF (i + 1) hi)) w513829 (by simp) w355501 w633204 w364377 hinj hneg w115161
  obtain ⟨G, hGX, w937673, w788687, w373992, w085432, w176743, w827160, w860476, w278565, w196684, w927910, w147256, w331883, w753479, w208213, w506725⟩ :=
    hR E (w034648 w229224 (by omega)) m j F' (fun z => E.v500975 (F' (t z).2)) x y Q q X τ' j₂ C c₀ ul ∅ hcard hm1 w677183 hmn
      hxy hj₂ w504469 (w570967 (j + 1) hj) (by simp only [htx]) (by simp only [w722735]) hQ w255491 hqz w676064
      (fun z => w604799 _ z (w570967 _ (hle z).2)) (by simp only [w722735]; exact w604799 _ x (w570967 j (by omega)))
      (by simp only [htx]; exact w604799 _ y (w570967 (j + 1) hj)) w513829 (by simp) w355501 w633204 w364377 w376249 w444464 w115161
  obtain ⟨b, b', w925635, w193087, w438970, hPb, w446130, w448542, w137647, hβ, w458178, w198273, w387727⟩ :=
    hL E (w034648 w809109 (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 w677183 hmn hr hF hF' w146135 hxy htx w722735
      hle hQ hS1 hS2 w224482 w255491 hqz w223311 w513829 hj₁ hj₂ hFi w504469 w441061
  obtain ⟨w555552, w495259⟩ :=
    hM E (w034648 w335936 (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 w677183 hmn hr hF hF' w146135 hxy htx w722735
      hle hQ hS1 hS2 w224482 w255491 hqz w223311 w513829 hj₁ hj₂ hFi w504469 w441061
  have hst :=
    hS E (w034648 cS (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 w677183 hmn hr hF hF' w146135 hxy htx w722735
      hle hQ hS1 hS2 w224482 w255491 hqz w223311 w513829 hj₁ hj₂ hFi w504469 w441061
  obtain ⟨w974855, w370372, w043532, w342645, w864074, w164615, w531197, w448801, w591158, w616980, w519288, w178661, w407826, w435255, w304031, w499271⟩ :=
    hP E (w034648 w593578 (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 w677183 hmn hr hF hF' w146135 hxy htx w722735
      hle hQ hS1 hS2 w224482 w255491 hqz w223311 w513829 hj₁ hj₂ hFi w504469 w441061
  obtain ⟨w483761, hny, w247376, w741570, w327277, w090229, w393249, w528487, w293533, w741462, w080558, w654911⟩ :=
    hN E (w034648 cN (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 w677183 hmn hr hF hF' w146135 hxy htx w722735
      hle hQ hS1 hS2 w224482 w255491 hqz w223311 w513829 hj₁ hj₂ hFi w504469 w441061
  have hx0 : (Function.update X x (E.w.w425505 1 (X x) fun o => ul c₀ * E.w.w623945 1 (X y) o)) = X := by
    rw [w355501, w555552, Function.update_eq_self]
  have w473619 : (1 : ℝ) ≤ E.Z ^ M := one_le_pow₀ w081952
  have w736493 : E.Z ^ 5 ≤ E.Z ^ M := pow_le_pow_right₀ w081952 (by omega)
  have w934531 : E.Z ^ 3 ≤ E.Z ^ M := pow_le_pow_right₀ w081952 (by omega)
  have w705480 : E.Z ^ 2 ≤ E.Z ^ M := pow_le_pow_right₀ w081952 (by omega)
  have w776354 : E.Z ≤ E.Z ^ M := by simpa using pow_le_pow_right₀ w081952 (show 1 ≤ M by omega)
  have w630199 : E.Z ^ k₀ ≤ E.sc.T := (w034648 k₀ (by omega)).2.1
  have w957931 : E.Z ^ (10 * M) ≤ E.sc.T := (w034648 (10 * M) (by omega)).2.1
  let Q' : v705012.w606507 E.w (w816080.depth E.sc m) E.g E.w229224 (w176697 x y) (∀ z : w176697 x y, w778835 E.w.D (q z.1))
      (w778835 E.w.D (q y)) (q x) (w508981 q x y) C E.S :=
    { D := D
      E := G
      X_eq := hGX.trans hDX.symm
      w800080 := w937673.trans w060523.symm
      w826658 := w788687.trans w404416.symm
      w691220 := w196684.trans w331258.symm
      w849215 := w278565.trans w394452.symm
      w309587 := w791596
      w165807 := w085432
      b := b
      b' := b'
      node := by rw [w512329, w176743]; exact w925635
      wide := by rw [w797468, w096345, w827160, w860476, ← w633204]; exact w193087
      w560302 := by rw [w797468, w096345, w827160, w860476]; exact w438970
      xs := fun v => E.w158919 (fun z => E.v500975 (F (t z).1)) q
        (Function.update X x (E.w.w425505 1 (X x) fun o => ul v * E.w.w623945 1 (X y) o))
      w265822 := fun v => by rw [w331258]; exact w387576 (ul v) (w115161 v)
      us := fun v => E.w158919 (fun z => E.v500975 (F' (t z).2)) q
        (Function.update X x (E.w.w425505 1 (X x) fun o => ul v * E.w.w623945 1 (X y) o))
      w713545 := fun v => by rw [w331258]; exact w208213 (ul v) (w115161 v)
      w632920 := fun v => by rw [w394452]; exact ((w495259 (ul v)).1).trans ((w495259 (ul c₀)).1).symm
      w977304 := fun v => by rw [w394452]; exact ((w495259 (ul v)).2.1).trans ((w495259 (ul c₀)).2.1).symm
      w360990 := fun v => by rw [w394452]; exact ((w495259 (ul v)).2.2).trans ((w495259 (ul c₀)).2.2).symm
      u' := E.w158919 (v776592 (fun z => E.v500975 (F' (t z).2)) x y) q X
      w919740 := w506725
      v₁ := v₁
      w930615 := (E.Z ^ k₀)⁻¹
      w960454 := by positivity
      w026093 := by
        show w530770 (E.S.v040221 (E.w158919 _ q _)) (E.S.w664428 G.w696289.X) ≤ _
        rw [hGX, w331883, w781481]; exact hst
      w974855 := w974855
      w370372 := w370372
      w555307 := by rw [hDX]; exact w043532
      w377020 := w342645
      w817025 := by rw [w060523]; exact w864074
      w007974 := w164615
      w161034 := by rw [hDX]; exact w531197
      w903251 := by rw [w060523]; exact w448801
      w298576 := by rw [hDX, w394452]; show w560912.w746031 _ _ (E.w158919 _ q _); rw [hx0]; exact w591158
      w563679 := by rw [hDX]; exact w616980
      w158823 := by rw [w060523, w394452]; show w560912.w746031 _ _ (E.w158919 _ q _); rw [hx0]; exact w519288
      w262878 := by rw [w060523]; exact w178661
      w413353 := by rw [hDX, w394452, w491521]; show w530770 (E.w158919 _ q _) _ ≤ _; rw [hx0]; exact w407826
      w501617 := by rw [w060523, w394452, w530491]; show w530770 (E.w158919 _ q _) _ ≤ _; rw [hx0]; exact w435255
      w712720 := by rw [hDX, w331883]; exact w304031
      w444132 := by rw [w060523, w147256]; exact w499271
      w975431 := by rw [w394452]; show |w225675 (E.S.v040221 _) ^ 2 - w225675 (E.S.v040221 (E.w158919 _ q _)) ^ 2| ≤ _; rw [hx0]; exact w483761
      w048350 := E.Z ^ M
      w589432 := w473619
      w518708 := ⟨by rw [w096345]; nlinarith, by rw [w860476]; nlinarith⟩
      w825179 := ⟨by
          rw [w096345]
          have h0 : 0 ≤ E.w368455 j₁ * Real.exp E.w348346 := by unfold w541013.w368455; positivity
          calc ((E.p.1.P : ℕ) : ℝ) ^ b * (E.w368455 j₁ * Real.exp E.w348346) ≤ E.Z ^ 3 * (E.g.β * E.Z ^ 2) :=
                mul_le_mul hPb w448542 h0 (by positivity)
            _ = E.g.β * E.Z ^ 5 := by ring
            _ ≤ E.g.β * E.Z ^ M := mul_le_mul_of_nonneg_left w736493 hβ, by
          rw [w860476]
          have h0 : 0 ≤ E.w368455 j₂ * Real.exp E.w348346 := by unfold w541013.w368455; positivity
          calc ((E.p.1.P : ℕ) : ℝ) ^ b' * (E.w368455 j₂ * Real.exp E.w348346) ≤ E.Z ^ 3 * (E.g.β * E.Z ^ 2) :=
                mul_le_mul w446130 w137647 h0 (by positivity)
            _ = E.g.β * E.Z ^ 5 := by ring
            _ ≤ E.g.β * E.Z ^ M := mul_le_mul_of_nonneg_left w736493 hβ⟩
      pow_le := ⟨le_trans hPb (le_trans w934531 (by simpa using pow_le_pow_right₀ w473619 (show 1 ≤ 3 by norm_num))),
        le_trans w446130 (le_trans w934531 (by simpa using pow_le_pow_right₀ w473619 (show 1 ≤ 3 by norm_num)))⟩
      w847700 := ⟨by rw [w394452]; show w225675 (E.S.v040221 (E.w158919 _ q _)) ^ 2 ≤ _; rw [hx0]; exact hny,
        by rw [w394452]; show w225675 (E.S.v040221 (E.w158919 _ q _)) ^ 2 ≤ _; rw [hx0]; exact w247376, w741570⟩
      w549019 := le_trans w198273 w776354
      w536597 := w387727
      w120621 := ⟨by
          rw [w148621]; show w850857 m (E.v500975 (F (t x).1)) + _ ≤ _; rw [htx]; exact w393249,
        by rw [w530491]; exact w741462, by rw [w491521]; exact w293533, by
          rw [w753479]; show w850857 m (E.v500975 (F' (t x).2)) + _ ≤ _; rw [htx]; exact w528487,
        by rw [w331883]; exact w654911,
        by rw [w147256]; exact w080558⟩
      w858998 := by
        show E.Z ^ M ≤ E.sc.T ^ ((1 : ℝ) / 10)
        calc E.Z ^ M = ((E.Z ^ M) ^ 10) ^ ((10 : ℕ) : ℝ)⁻¹ :=
              (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
          _ ≤ E.sc.T ^ ((1 : ℝ) / 10) := by
              rw [show ((1 : ℝ) / 10) = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
              exact Real.rpow_le_rpow (by positivity) (by rw [← pow_mul, mul_comm]; exact w957931) (by positivity)
      w211348 := ⟨by rw [hDX]; exact w327277, by rw [w060523]; exact w090229⟩ }
  have hcmp : w530770 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q (Function.update X x (E.w.w425505 1 (X x) fun o => ul c₀ * E.w.w623945 1 (X y) o)))) (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q (Function.update X x (E.w.w425505 1 (X x) fun o => ul c₀ * E.w.w623945 1 (X y) o)))) ≤
      w530770 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q (Function.update X x (E.w.w425505 1 (X x) fun o => ul c₀ * E.w.w623945 1 (X y) o)))) (E.S.v040221 (E.w158919 (v776592 (fun z => E.v500975 (F' (t z).2)) x y) q X)) +
        K * (E.Z ^ M) ^ K * ((E.Z ^ k₀)⁻¹ + E.sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
    rw [← w394452]
    exact hK E.w (w816080.depth E.sc m) E.g E.w229224 (w176697 x y) _ _ (q x) (w508981 q x y) C E.cp E.p E.S Q'
  rw [hx0] at hcmp
  have w032394 := w275546 (K := K) (T := E.sc.T) (k := k) (M := M) (Nat.le_ceil K) hK1 hZ2 rfl w630199
  have w038255 : (fun z => E.v500975 (F ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).1)) =
      (fun z => E.v500975 (F (t z).1)) := by
    funext z
    by_cases hzy : z = y
    · subst hzy; simp [w722735]
    · by_cases hzx : z = x
      · subst hzx; simp [Function.update_apply, hzy, htx]
      · simp [Function.update_apply, hzy, hzx]
  have w342257 : (fun z => E.v500975 (F' ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).2)) =
      v776592 (fun z => E.v500975 (F' (t z).2)) x y := by
    funext z
    unfold v776592
    by_cases hzy : z = y
    · subst hzy; simp [Function.update_apply, Ne.symm hxy, htx]
    · by_cases hzx : z = x
      · subst hzx; simp [Function.update_apply, hzy, w722735]
      · simp [Function.update_apply, hzy, hzx]
  unfold w541013.w039934
  rw [w038255, w342257]
  linarith

end w920300.w541013

end

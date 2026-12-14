import P.M65108
import P.M96639

namespace w439130.w660845.w517469
open NumberField Polynomial w357961 w439130.D v896959
open w906888

theorem w690727 {cd cp : ℕ → ℕ → ℕ} {B : ℕ} (hD : w340834 cd) (hS : w669113 cp)
    (hA : w703221) {a N : ℕ} {F : Type} [Field F] [NumberField F]
    (hC : ∀ J : ℝ, B * w093581 F ≤ J → w509073 F (Fin 5) (Fin 2) 2 1 (w117922 a N) B J) (ha : 1 ≤ a) (hN : 2 ≤ N)
    {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} {α β : 𝓞 F} {lam : MvPolynomial (Fin 2) (𝓞 F)} {Λ L h : ℝ} {m₀ : 𝓞 F}
    {z : Fin 5 → 𝓞 F} (hID : w913361 a N Λ G α β lam) (hΛ : Λ ≤ L) (w831488 : 1 ≤ L)
    (w462405 : w980936 a N L G h m₀ z)
    (hh : 4 * ((w117922 a N : ℝ) * ((cd a N : ℝ) + cp a N + 1) * ((B : ℝ) + 1)) * L ≤ h)
    (w285666 : B * w093581 F ≤ 2 * h) : False := by
  have w143865 := w669024 a N
  have w630399 : 16 * a ≤ w117922 a N := by
    have h1 : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ (by omega)
    have h2 : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
    unfold w117922
    nlinarith
  have hwk : a * N ^ 2 + 1 ≤ w117922 a N := by
    have h1 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
    unfold w117922
    nlinarith
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ (cd a N : ℝ) + cp a N := by positivity
  obtain ⟨w513829, w998525, w482950, hca, hγ, w354958⟩ := w336517 (w := a * N ^ 2 + 1) (h := h) (L := L)
    (B := (B : ℝ)) (D := (cd a N : ℝ) + cp a N) ha w630399 w143865 hwk hB0 hD0 w831488 hh
  obtain ⟨J, w485398⟩ : ∃ J : ℝ, J = 8 * a * h := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (h + L) / J := ⟨_, rfl⟩
  rw [← w485398] at w513829 w482950 w354958 hca hγ
  rw [← hc] at hca hγ
  have hc0 : 0 ≤ c := by rw [hc]; exact div_nonneg (by linarith) w513829.le
  have w277847 : c * J = h + L := by rw [hc]; exact div_mul_cancel₀ _ w513829.ne'
  have w086831 : B * w093581 F ≤ J := by
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have w767044 : 0 ≤ h := by linarith
    rw [w485398]
    nlinarith
  obtain ⟨E₁, w371426, w305388, w583719⟩ := hD a N F G α β lam Λ hID
  obtain ⟨E₂, w463963, w575180, w478574⟩ := hS a N F G L h m₀ z (hID.tow001274.mono hΛ) w462405
  have w170365 := hC J w086831
  have hz : ∀ l, w168457 (z l) ≤ c * wt a l * J ∧ c * wt a l ≤ 1 / 4 := fun l => by
    refine ⟨?_, ?_⟩
    · calc w168457 (z l) ≤ wt a l * (h + L) := w462405.size l
        _ = c * wt a l * J := by rw [← w277847]; ring
    · have := mul_le_mul_of_nonneg_left (w569586 ha l) hc0
      linarith
  have hρ : ∀ i, w837088 (w117922 a N) B J (w687699 G m₀ i) ∧ MvPolynomial.eval z (w687699 G m₀ i) = 0 :=
    fun i => ⟨⟨(w462405.rel i).1, fun m => le_trans (mul_le_mul_of_nonneg_left ((w462405.rel i).2.1 m) hB0) w482950⟩,
      (w462405.rel i).2.2⟩
  have w225198 : ∀ j < 1, (fun _ => v989661 a N + 1) j ≤ w117922 a N ∧ z ((fun _ => (0 : Fin 5)) j) ≠ 0 ∧
      0 ≤ (fun _ => c * v989661 a N) j ∧ (fun _ => c * v989661 a N) j + 1 / (w117922 a N : ℝ) ≤
        ((fun _ => v989661 a N + 1) j : ℕ) * (w370835 (z ((fun _ => (0 : Fin 5)) j)) / J) := fun j _ => by
    refine ⟨w143865, w462405.ne.2, by positivity, le_trans hγ ?_⟩
    gcongr
    exact w462405.norm
  have hMk : w370835 (E₁ * E₂) ≤ w117922 a N * J := by
    have h1 := w936728 (E₁ * E₂)
    have h2 := w439130.F.w315140.w120012 E₁ E₂
    have h4 : 1 + Λ ≤ 1 + L := by linarith
    have h3 : (cd a N : ℝ) * (1 + Λ) ≤ cd a N * (1 + L) := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    push_cast at w354958 w575180
    linarith
  obtain ⟨p, hp, σ, hu, hkp, w225853⟩ := w170365 z (w687699 G m₀) (fun _ => 0) (fun _ => v989661 a N + 1)
    (fun l => c * wt a l) (fun _ => c * v989661 a N) (E₁ * E₂) hz hρ w225198 (mul_ne_zero w371426 w463963) hMk
  rw [map_mul, IsUnit.mul_iff] at hu
  have w730030 := w583719 p σ hu.1 hkp
  obtain ⟨w736285, w254759, hxz, hx0, hm0⟩ := w478574 p σ hu.2
  obtain ⟨Q, w146387, w662433, w996371, w759951⟩ := hA a N p hkp (G.map (MvPolynomial.map σ)) (σ m₀) (fun l => σ (z l))
    _ _ _ w736285 w730030 w254759 hxz hx0 hm0 fun q => w498519 σ m₀ z q (w462405.rel q).2.2
  apply w759951
  apply w225853 Q
  simp only [w433610] at w996371
  exact w648586 w146387 (w792403 hc0 w662433) w996371

theorem w824393 {cm w729349 cd cp : ℕ → ℕ → ℕ} {B a N : ℕ} (hM : w735129 cm) (hQ : w478571 w729349)
    (hD : w340834 cd) (hS : w669113 cp) (hA : w703221) {F : Type} [Field F] [NumberField F]
    (hC : ∀ J : ℝ, B * w093581 F ≤ J → w509073 F (Fin 5) (Fin 2) 2 1 (w117922 a N) B J) {G : (w387038 F)[X]} {α β : F}
    {lam : w387038 F} (w196031 : v999155 a N G α β lam) {s t : F} (hst : G.eval₂ (MvPolynomial.eval ![1, t]) s = 0) :
    w351061.ht t ≤ w305037 cm w729349 cd cp (fun _ => B) a N * (w255201 G α β lam + w093581 F) := by
  by_contra hlt
  rw [not_le, mul_add] at hlt
  have w810295 := w117629 a N
  have hBC : B + 1 ≤ w305037 cm w729349 cd cp (fun _ => B) a N := by
    unfold w906888.w305037
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hfe := (w602543 (F := F))
  have w954294 := w340527 G α β lam
  obtain ⟨X, hX⟩ : ∃ X, X = w255201 G α β lam + w697787 F := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ((w729349 a N : ℝ) + 1) * ((cm a N : ℝ) + 1) * X := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (w117922 a N : ℝ) * ((cd a N : ℝ) + cp a N + 1) * ((B : ℝ) + 1) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by linarith
  have w672386 : (0 : ℝ) ≤ cm a N := Nat.cast_nonneg _
  have w173639 : (0 : ℝ) ≤ w729349 a N := Nat.cast_nonneg _
  have w831488 : 1 ≤ L := by
    rw [hL]
    have : (1 : ℝ) ≤ ((w729349 a N : ℝ) + 1) * ((cm a N : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    nlinarith
  have hP1 : 1 ≤ P := by
    rw [hP]
    have h1 : (5 : ℝ) ≤ w117922 a N := by exact_mod_cast w810295
    have h2 : (1 : ℝ) ≤ (cd a N : ℝ) + cp a N + 1 := by
      have := (Nat.cast_nonneg (cd a N) : (0 : ℝ) ≤ _)
      have := (Nat.cast_nonneg (cp a N) : (0 : ℝ) ≤ _)
      linarith
    have h3 : (1 : ℝ) ≤ (B : ℝ) + 1 := by linarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ _)]
    have h4 := one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ w117922 a N) h2
    exact one_le_mul_of_one_le_of_one_le h4 h3
  have w298823 : (cm a N : ℝ) * X ≤ L := by
    rw [hL]
    nlinarith
  have w007735 : (w729349 a N : ℝ) * ((cm a N : ℝ) * X + w697787 F) ≤ L := by
    rw [hL]
    have : w697787 F ≤ X := by linarith
    nlinarith
  have hCX : (w305037 cm w729349 cd cp (fun _ => B) a N : ℝ) * X = 8 * P * L := by
    rw [hP, hL]
    unfold w906888.w305037
    push_cast
    ring
  have w372978 : (w305037 cm w729349 cd cp (fun _ => B) a N : ℝ) * w697787 F ≤ w305037 cm w729349 cd cp (fun _ => B) a N * w093581 F :=
    mul_le_mul_of_nonneg_left (w077420 F) (Nat.cast_nonneg _)
  have w819175 : (0 : ℝ) ≤ w305037 cm w729349 cd cp (fun _ => B) a N := Nat.cast_nonneg _
  have w294424 : (0 : ℝ) ≤ w305037 cm w729349 cd cp (fun _ => B) a N * w255201 G α β lam := mul_nonneg w819175 w954294
  have w619423 : 8 * P * L < w351061.ht t := by
    rw [← hCX, hX, mul_add]
    linarith
  have w635522 : w305037 cm w729349 cd cp (fun _ => B) a N * w093581 F < w351061.ht t := by linarith
  have hPL : L ≤ P * L := le_mul_of_one_le_left (by linarith) hP1
  rcases hM a N F G α β lam ((cm a N : ℝ) * X) w196031 (by rw [hX]) s t hst with
    w387345 | ⟨G', α', β', w952561, s', t', hID, hres, hst', w774704, hinf⟩
  · linarith
  obtain ⟨m₀, z, w462405⟩ := hQ a N F G' s' t' ((cm a N : ℝ) * X) w196031.a1 w196031.N2 hID.tow001274 hres hst' hinf
  have w811058 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (le_trans (Nat.le_succ _) hBC))
    (zero_le_one.trans (hfe.trans (w077420 F)))
  exact w690727 hD hS hA hC w196031.a1 w196031.N2 hID w298823 w831488 (w462405.mono w007735)
    (by rw [← hP]; linarith) (by linarith)

end w439130.w660845.w517469

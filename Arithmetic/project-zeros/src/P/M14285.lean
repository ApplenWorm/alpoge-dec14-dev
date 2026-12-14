module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M86618
public import P.M67785
public import P.M09613
public import P.M59781
public import P.M00314

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w444494

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

theorem w595755 {r : ℕ} {C δ o Θ A s : ℝ} (h1r : 1 ≤ r) (w819175 : 1 ≤ C) (w522544 : 0 ≤ δ) (w116903 : 0 ≤ o)
    (w285456 : 100 ≤ Θ) (hs : 0 ≤ s) :
    (10 * r : ℝ)⁻¹ * ((C * r * δ + C * r ^ 2 * o + Θ ^ (-(A + 1))) * s + 2 * (Θ ^ (-(A + 1)) * s)) + 2 * 0 ≤
      (C * δ + C * r ^ 2 * o + Θ ^ (-A)) * s := by
  have w423507 : (0 : ℝ) < Θ := lt_of_lt_of_le (by norm_num) w285456
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast h1r
  have hA : Θ ^ (-(A + 1)) ≤ Θ ^ (-A) / 100 := by
    rw [show -(A + 1) = -A + -1 by ring, Real.rpow_add w423507, Real.rpow_neg_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) w285456) (Real.rpow_pos_of_pos w423507 _).le
  have w626069 : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos w423507 _).le
  have hp : 0 ≤ Θ ^ (-A) := (Real.rpow_pos_of_pos w423507 _).le
  have w376357 : 0 ≤ (10 * r : ℝ)⁻¹ := by positivity
  have w628131 : (10 * r : ℝ)⁻¹ ≤ 1 / 10 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  have w593734 : (10 * r : ℝ)⁻¹ * (C * r * δ) ≤ C * δ := by
    have : (10 * r : ℝ)⁻¹ * (C * r * δ) = C * δ / 10 := by field_simp
    rw [this]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C) w522544]
  have w362322 : (10 * r : ℝ)⁻¹ * (C * r ^ 2 * o) ≤ C * r ^ 2 * o := by
    have hp2 : 0 ≤ C * r ^ 2 * o := by positivity
    nlinarith
  have w058641 : (10 * r : ℝ)⁻¹ * (3 * Θ ^ (-(A + 1))) ≤ Θ ^ (-A) := by nlinarith
  have e1 : (10 * r : ℝ)⁻¹ * ((C * r * δ + C * r ^ 2 * o + Θ ^ (-(A + 1))) * s + 2 * (Θ ^ (-(A + 1)) * s)) +
      2 * 0 = ((10 * r : ℝ)⁻¹ * (C * r * δ) + (10 * r : ℝ)⁻¹ * (C * r ^ 2 * o) +
        (10 * r : ℝ)⁻¹ * (3 * Θ ^ (-(A + 1)))) * s := by ring
  rw [e1]
  exact mul_le_mul_of_nonneg_right (by linarith) hs

theorem w695900 (hH : w416668) (hT : w920300.v193216.w103517) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (w007812 : ℕ) (D R o ε U δ : ℝ),
    w665743.w864537 ce c B x sc h → v274379 c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → w211475 η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ w007812 →
    (w007812 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    w648824.w841544 sc →
    ∀ S : w908784 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ : ℕ) [NeZero Q₀], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₀ →
      Real.log Q₀ ≤ U - C * sc.n - c * Real.log sc.T + 5 * Real.log sc.T →
    ∀ J₀ : ∀ α : σ₀ × Fin (r + 1), w.w514595 sc Q₀ ((w476590 r (g α.1) α.2).w321324 h η),
      Le (w961946 (Q := fun _ : σ₀ × Fin (r + 1) => Q₀) (q := fun _ => q'))
        (w889322.v361912 fun α => (J₀ α).tow223076.tow889322)
        (w748150 r S.st.y q' (Real.toNNReal (2 / 5 * h)) w007812)
        ((C * δ + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨w192488, hP0⟩ := w248216.w902145 hH
  obtain ⟨w737882, w513159⟩ := w248216.w988689 hH hT
  obtain ⟨w632870, hId⟩ := w248216.w072320 hH hT
  refine ⟨max w192488 (max w737882 w632870), fun ce hce => ?_⟩
  have w009657 : w192488 ≤ ce := le_trans (le_max_left _ _) hce
  have w462188 : w737882 ≤ ce := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hce
  have w548485 : w632870 ≤ ce := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hce
  obtain ⟨C1, hP0⟩ := hP0 ce w009657
  obtain ⟨w171972, w513159⟩ := w513159 ce w462188
  refine ⟨max C1 (max w171972 1), fun C hC A => ?_⟩
  have w821773 : C1 ≤ C := le_trans (le_max_left _ _) hC
  have w221389 : w171972 ≤ C := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hC
  have w819175 : (1 : ℝ) ≤ C := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hC
  obtain ⟨c1, hP0⟩ := hP0 C w821773
  obtain ⟨c2, w513159⟩ := w513159 C w221389 (A + 1)
  obtain ⟨w915672, hId⟩ := hId ce w548485 (A + 1)
  refine ⟨max c1 (max c2 (max w915672 3000)), fun c hc => ?_⟩
  have hc1 : c1 ≤ c := le_trans (le_max_left _ _) hc
  have w009678 : c2 ≤ c := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hc
  have hc3 : w915672 ≤ c := le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hc
  have w148024 : 3000 ≤ c := le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hc
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ w007812 D R o ε U δ w978939 w878374 h1r hrm hmn w531083 w458178 w387727 w724704 hlq hq'
    w569335 w424376 hε0 w316566 hD0 hD1 hR1 w713276 w116903 w122121 w522544 w721042 w315701 w889606 S Q₀ _ w686030 w321040 w565058 J₀
  obtain ⟨Q₁, w414008, w212263, w499169, w704292, w797062, w432559, ⟨J⟩⟩ := hP0 c hc1 Θ B x w sc h η m r σ₀ g q q' U w978939
    w878374 h1r hrm hmn w531083 hlq hq' w721042 w315701 w889606 Q₀ w686030 w321040 w565058
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.w487912
  have w420040 : sc.T ≤ h := le_trans (le_self_pow₀ w857782 (by omega)) w978939.w712866
  have w767044 : 0 < h := lt_of_lt_of_le w404670 w420040
  have w417284 : h ≤ sc.G := by
    have w646872 : (1 : ℝ) ≤ h * sc.T := by nlinarith
    calc h ≤ h * sc.T := le_mul_of_one_le_right w767044.le w857782
      _ ≤ (h * sc.T) ^ c := le_self_pow₀ w646872 (by omega)
      _ ≤ sc.G := w978939.w919198
  have w736210 : 0 < sc.G := lt_of_lt_of_le w767044 w417284
  set R' : ℕ := ⌈2 / 5 * h * sc.G ^ 2⌉₊ with w670018
  have w313588 : 2 / 5 * h * sc.G ^ 2 ≤ R' := Nat.le_ceil _
  have w062886 : (R' : ℝ) ≤ sc.G ^ 4 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 / 5 * h * sc.G ^ 2 by positivity)
    have w005050 : (100 : ℝ) ≤ sc.G := le_trans sc.w487912 (w420040.trans w417284)
    have h2 : h * sc.G ^ 2 ≤ sc.G ^ 3 := by
      calc h * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := mul_le_mul_of_nonneg_right w417284 (by positivity)
        _ = sc.G ^ 3 := by ring
    have h3 : 2 * sc.G ^ 3 ≤ sc.G ^ 4 := by
      calc 2 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = sc.G ^ 4 := by ring
    have h4 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have w979538 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ :=
    hq'.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ w857782)) w686030)
  have hle := w513159 c w009678 Θ B x w sc h η m r σ₀ g q q' w007812 D R o ε U δ w978939 w878374 h1r hrm hmn w531083 w458178 w387727 w724704 hlq
    hq' w569335 w424376 hε0 w316566 hD0 hD1 hR1 w713276 w116903 w122121 w522544 w721042 w315701 w889606 S Q₀ Q₁ w686030 w212263 w499169 w704292 w797062
    w432559 J R' w313588 w062886
  have w752278 := hId c hc3 Θ B x w sc h η m r σ₀ g w978939 w878374 h1r hrm hmn w531083 w889606 w713276 Q₁ Q₀ w499169 w432559
    w979538 J J₀ R' w313588 w062886
  have h1 := w257263 hle w752278
  have h2 := w196144 h1 (10 * r : ℝ≥0)⁻¹
  have hr0 : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast h1r
    positivity
  have h3 : w623087 (((w889322.v361912 fun α => (J₀ α).tow223076.tow889322).smul (10 * r : ℝ≥0)).smul (10 * r : ℝ≥0)⁻¹)
      (w889322.v361912 fun α => (J₀ α).tow223076.tow889322) 0 := by
    intro X hX
    show dist ((10 * r : ℝ≥0)⁻¹ • ((10 * r : ℝ≥0) • _)) _ ≤ 0
    rw [smul_smul, inv_mul_cancel₀ hr0, one_smul, dist_self]
  have h4 := w257263 h2 h3
  refine w879698 h4 ?_
  have hinv : (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (10 * r : ℝ)⁻¹ := by push_cast; ring
  rw [hinv]
  exact w595755 h1r w819175 w522544 w116903 w878374.ge (Real.sqrt_nonneg _)

end w920300.v599355.w444494

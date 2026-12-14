import P.M48614
import P.M28497

noncomputable section
namespace w439130.V.w618655.v477383
open w439130.V.v801307 w439130.V.w618655.v477383.w067918

theorem w052170 : w542569 := by
  intro w392772 G G' w723954 wide algebra short bound γ α β σ _ _ _ _ den num e u n k d a a' κ E g
    r₁ hn hsize hden hnum hr₁
  classical
  have hG : w767388 G := w723954.1
  have hg1 : 1 ≤ g := by omega
  set r : ℝ := min r₁ 1 with w125413
  have w939040 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hr : 1 ≤ g * r := by
    rcases min_cases r₁ 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [w125413, h] <;> linarith
  have hr1 : r ≤ 1 := min_le_right _ _
  have hr0 : 0 < r := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg g : (0 : ℝ) ≤ g)
    linarith
  let _ : Fintype (w209972 σ κ) :=
    @Fintype.ofFinite _ (Finsupp.finite_of_degree_eq κ).to_subtype
  set m : ℕ := Fintype.card (w209972 σ κ) with hm
  have w542088 : m ≤ (κ + 1) ^ Fintype.card σ := w657742 σ κ
  set c₀ := (algebra d g n k a a' κ E hn).choose with hc₀
  have w563920 : c₀ ≤ G (d + g + n + k + a + a' + κ + E) :=
    (algebra d g n k a a' κ E hn).choose_spec.1
  set w915899 : ℕ := G (d + m) with w177481
  have w579527 : (short d (w209972 σ κ)).choose ≤ w915899 :=
    (short d (w209972 σ κ)).choose_spec.1
  set N₂ : ℕ := G (g + 1) with hN₂
  set W₀ : ℕ := κ * k + w915899 + 2 with w783065
  set w369169 : ℕ := G g * (k + 1) + 2 * d with w773064
  set T : ℕ := k + a * k + (d + 1 + E) * w369169 + 2 * W₀ with hT
  set A : ℕ := c₀ * T + 1 + a' * W₀ + d * a' * W₀ with hA
  set Γ : ℕ → ℕ := fun j => 4 * A * g * (4 * W₀ * d * g + 1) ^ j with hΓ
  have w945697 : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j :=
    w820749 A W₀ d g hr
  set w135599 : ℕ := ∑ j ∈ Finset.range d, Γ j with w031514
  set K₁ : ℕ := k + d * (2 * w369169 + W₀ + m * W₀ + m.factorial) with hK₁
  set k₀ : ℕ := G (d + g + n + k + a + a' + κ + E + w135599) with hk₀
  set k' : ℕ := k₀ + k + 2 + T + w135599 + N₂ + K₁ with hk'
  have w660213 : 0 < k' := by omega
  set ρ' := (wide d (v409706 α β (w209972 σ κ))
    (β ⊕ Bool ⊕ (w209972 σ κ) × (w209972 σ κ)) n (d + 1) k' hn w660213).choose with w694965
  have w846097 := (wide d (v409706 α β (w209972 σ κ))
    (β ⊕ Bool ⊕ (w209972 σ κ) × (w209972 σ κ)) n (d + 1) k' hn w660213).choose_spec.1
  set X : ℕ := d + Fintype.card (v409706 α β (w209972 σ κ)) +
    Fintype.card (β ⊕ Bool ⊕ (w209972 σ κ) × (w209972 σ κ)) + n +
    (d + 1) + k' with hX
  set R : ℕ := 4 * g * (w915899 + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * G X with hR
  have w889387 : R ≤ G' g := by
    have h0 : ∀ x, x ≤ g → x ≤ G^[0] g := fun x h => h
    have w579870 := h0 d (by omega)
    have w143865 := h0 n (by omega)
    have w532320 := h0 k (by omega)
    have ha0 := h0 a (by omega)
    have w916769 := h0 a' (by omega)
    have w336326 := h0 κ (by omega)
    have w076856 := h0 E (by omega)
    have hα0 := h0 (Fintype.card α) (by omega)
    have w814361 := h0 (Fintype.card β) (by omega)
    have w732630 := h0 (Fintype.card σ) (by omega)
    have h1 := w016201 hG 1 g
    have h2 := w016201 hG 2 g
    have h4 := w016201 hG 4 g
    have w376869 := w016201 hG 8 g
    have w078760 : m ≤ G^[3] g := w542088.trans (v049081 hG (v707039 hG w336326 h1) w732630)
    have w634966 : w915899 ≤ G^[5] g := v073861 hG (v119957 hG (v707039 hG w579870 w078760) le_rfl)
    have w864856 : N₂ ≤ G^[3] g := v073861 hG (v707039 hG (h0 g le_rfl) h1)
    have w746264 : c₀ ≤ G^[2] g :=
      w563920.trans (v073861 hG (v119957 hG (v707039 hG (h0 g le_rfl) (h0 g le_rfl))
        le_rfl |>.trans' (by omega)))
    have w083748 : W₀ ≤ G^[7] g := v707039 hG (v707039 hG (v904578 hG w336326 w532320) w634966) h2 |>.trans
      (w496146 hG (by norm_num) g)
    have w784595 : w369169 ≤ G^[4] g := (v707039 hG (v904578 hG (v073861 hG (h0 g le_rfl))
      (v707039 hG w532320 h1)) (v904578 hG h2 w579870)).trans (w496146 hG (by norm_num) g)
    have w102513 : T ≤ G^[9] g := (v707039 hG (v707039 hG (v707039 hG w532320 (v904578 hG ha0 w532320))
      (v904578 hG (v707039 hG (v707039 hG w579870 h1) w076856) w784595)) (v904578 hG h2 w083748)).trans
      (w496146 hG (by norm_num) g)
    have w344880 : A ≤ G^[13] g := (v707039 hG (v707039 hG (v707039 hG (v904578 hG w746264 w102513) h1)
      (v904578 hG w916769 w083748)) (v904578 hG (v904578 hG w579870 w916769) w083748)).trans
      (w496146 hG (by norm_num) g)
    have w932837 : 4 * W₀ * d * g + 1 ≤ G^[11] g := (v707039 hG (v904578 hG (v904578 hG
      (v904578 hG h4 w083748) w579870) (h0 g le_rfl)) h1).trans (w496146 hG (by norm_num) g)
    have w031514 : w135599 ≤ G^[17] g := by
      have hle : w135599 ≤ d * (4 * A * g * (4 * W₀ * d * g + 1) ^ d) := by
        refine (Finset.sum_le_card_nsmul (Finset.range d) Γ (4 * A * g * (4 * W₀ * d * g + 1) ^ d)
          fun j hj => ?_).trans_eq (by rw [Finset.card_range, smul_eq_mul])
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
          (Finset.mem_range.mp hj).le)
      exact hle.trans ((v904578 hG w579870 (v904578 hG (v904578 hG (v904578 hG h4 w344880) (h0 g le_rfl))
        (v049081 hG w932837 w579870))).trans (w496146 hG (by norm_num) g))
    have w414586 : k₀ ≤ G^[19] g := v073861 hG ((v707039 hG (v119957 hG
      (v707039 hG (h0 g le_rfl) (h0 g le_rfl)) (by norm_num : 1 ≤ 1) |>.trans' (by omega)) w031514).trans
      (w496146 hG (by norm_num) g))
    have w295829 : K₁ ≤ G^[12] g := (v707039 hG w532320 (v904578 hG w579870 (v707039 hG (v707039 hG (v707039 hG
      (v904578 hG h2 w784595) w083748) (v904578 hG w078760 w083748)) (v435866 hG w078760)))).trans
      (w496146 hG (by norm_num) g)
    have w994634 : k' ≤ G^[25] g := (v707039 hG (v707039 hG (v707039 hG (v707039 hG (v707039 hG
      (v707039 hG w414586 w532320) h2) w102513) w031514) w864856) w295829).trans
      (w496146 hG (by norm_num) g)
    have w568529 : Fintype.card (v409706 α β (w209972 σ κ)) ≤ G^[8] g := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      exact (v707039 hG (v707039 hG hα0 w814361) (v707039 hG h4 (v707039 hG w078760
        (v904578 hG w078760 (v904578 hG w078760 h2))))).trans (w496146 hG (by norm_num) g)
    have w132578 : Fintype.card (β ⊕ Bool ⊕ (w209972 σ κ) ×
        (w209972 σ κ)) ≤ G^[6] g := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
      exact (v707039 hG w814361 (v707039 hG h2 (v904578 hG w078760 w078760))).trans
        (w496146 hG (by norm_num) g)
    have w148603 : X ≤ G^[30] g := (v707039 hG (v707039 hG (v707039 hG (v707039 hG (v707039 hG w579870
      w568529) w132578) w143865) (v707039 hG w579870 h1)) w994634).trans (w496146 hG (by norm_num) g)
    have hR : R ≤ G^[40] g := (v707039 hG (v707039 hG (v904578 hG (v904578 hG h4 (h0 g le_rfl))
      (v707039 hG w634966 h1)) (v707039 hG (v904578 hG (v904578 hG w376869 w076856) (v049081 hG w579870 h2)) h1))
      (v904578 hG (v707039 hG w864856 h1) (v073861 hG w148603))).trans
      (w496146 hG (by norm_num) g)
    have hj := w723954.2 g
    rw [Function.iterate_one] at hj
    exact hR.trans ((w519721 hG (by norm_num) g).trans hj)
  have w157310 : (0 : ℝ) < R := by positivity
  have w181890 : (R : ℝ) = 4 * g * (w915899 + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * G X := by
    rw [hR]
    push_cast
    ring
  have w953708 : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le w846097) (Nat.cast_nonneg _)
  set ρ : ℝ := 1 / R with hρ
  have w401770 : 0 < ρ := by positivity
  have hR₁ : (0 : ℝ) ≤ 4 * g * (w915899 + 1) := by positivity
  have hR₂ : (0 : ℝ) ≤ 8 * E * d ^ 2 := by positivity
  have w791105 : (0 : ℝ) ≤ (N₂ + 1) * G X := by positivity
  have w653026 : ρ ≤ 1 := by
    rw [hρ, div_le_one w157310, w181890]
    linarith
  have w840424 : (4 * g * (w915899 + 1) : ℝ) ≤ R := by
    rw [w181890]
    linarith
  have w749410 : ρ ≤ r / (4 * (w915899 + 1)) := by
    rw [hρ, div_le_div_iff₀ w157310 (by positivity), one_mul]
    have h1 : r * (4 * g * (w915899 + 1)) ≤ r * R := mul_le_mul_of_nonneg_left w840424 hr0.le
    have h2 := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 4 * (w915899 + 1))
    linarith
  have w499485 : ρ ≤ 1 / (8 * E * d ^ 2 + 1) := by
    rw [hρ]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [w181890]
    linarith
  have w821099 : ρ ≤ ρ' / (N₂ + 1) := by
    rw [hρ, div_le_div_iff₀ w157310 (by positivity), one_mul]
    have h1 : ((N₂ + 1) * G X : ℝ) ≤ R := by
      rw [w181890]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 w953708.le
    have h3 := mul_le_mul_of_nonneg_left w846097 (by positivity : (0 : ℝ) ≤ N₂ + 1)
    linarith
  refine ⟨ρ, ?_, w392725 w392772 hG wide algebra short bound den num e u hn hg1
    (by omega) (by omega) hden hnum hr0 hr1 (min_le_left _ _) w579527 w783065 w773064 hT hA w945697 hK₁ le_rfl
    w660213 w401770 w653026 w749410 w499485 w821099⟩
  rw [hρ, mul_one_div, le_div_iff₀ w157310, one_mul]
  exact_mod_cast w889387

end w439130.V.w618655.v477383

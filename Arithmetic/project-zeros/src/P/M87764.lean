module

public import P.M91504
public import P.M99929
public import P.M01237
public import P.M13864
public import P.M49432
public import P.M86260
public import P.M09036
public import P.M66125
public import P.M26011
public import P.M23469

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w155638
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem w305471 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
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
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∀ v : 𝓞 L, E.p.1.ι (τ • v) = 0 → E.p.1.ι (τ' • v) = 1 → NumberField.house (v : L) ≤ E.sc.T ^ 62 →
      dist (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q (Function.update X x (E.w.w425505 1 (X x) fun o => v * E.w.w623945 1 (X y) o))))
          (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q X)) ≤ (E.Z ^ k)⁻¹ ∧
      dist (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q (Function.update X x (E.w.w425505 1 (X x) fun o => v * E.w.w623945 1 (X y) o))))
          (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q (Function.update X x (E.w.w425505 1 (X x) fun o => (1 : 𝓞 L) * E.w.w623945 1 (X y) o)))) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨w229224, hR⟩ := w542054 hH κ
  obtain ⟨w591178, hC⟩ := w003611 (L := L)
  refine ⟨w229224 + w591178 + (k + 1) + 1, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 w677183 hmn hr hF hF' w146135 hxy htx w722735 hle hQ hS1
    hS2 w224482 w255491 hqz w223311 w513829 hj₁ hj₂ hFi w504469 w441061 v w961853 hv1 w735866
  have w034648 : ∀ c' : ℕ, c' ≤ w229224 + w591178 + (k + 1) + 1 → E.v364617 c' := fun _ h => hE.mono h
  have w610489 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  obtain ⟨C, _, _, c₀, v₁, ul, w355501, w781481, w633204, w364377, hinj, -, hneg, -, w115161⟩ :=
    hC E (w034648 w591178 (by omega)) τ τ rfl
  obtain ⟨C', _, _, w870404, v₁', w024310, w720648, w008799, w348703, w706780, w376249, -, w444464, -, w462817⟩ :=
    hC E (w034648 w591178 (by omega)) τ' τ' rfl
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
  obtain ⟨D, -, -, -, -, -, w512329, -, -, -, w331258, hDF, -, -, -, w387576, -⟩ :=
    hR E (w034648 w229224 (by omega)) m i F (fun z => E.v500975 (F (t z).1)) x y Q q X τ j₁ C c₀ ul {τ • v} hcard hm1 w677183 hmn
      hxy hj₁ hFi (hbF (i + 1) hi) (by simp only [htx]) (by simp only [w722735]) hQ w255491 hqz w676064
      (fun z => w604799 _ z (hbF _ (hle z).1)) (by simp only [w722735]; exact w604799 _ x (hbF i (by omega)))
      (by simp only [htx]; exact w604799 _ y (hbF (i + 1) hi)) w513829 (by simp) w355501 w633204 w364377 hinj hneg w115161
  obtain ⟨G, -, -, -, -, -, w176743, -, -, -, w196684, w927910, -, -, -, w208213, -⟩ :=
    hR E (w034648 w229224 (by omega)) m j F' (fun z => E.v500975 (F' (t z).2)) x y Q q X τ' j₂ C' w870404 w024310 {τ' • v} hcard hm1
      w677183 hmn hxy hj₂ w504469 (w570967 (j + 1) hj) (by simp only [htx]) (by simp only [w722735]) hQ w255491 hqz w676064
      (fun z => w604799 _ z (w570967 _ (hle z).2)) (by simp only [w722735]; exact w604799 _ x (w570967 j (by omega)))
      (by simp only [htx]; exact w604799 _ y (w570967 (j + 1) hj)) w513829 (by simp) w720648 w348703 w706780 w376249 w444464 w462817
  have w463900 : ∀ u : 𝓞 L, NumberField.house (u : L) ≤ E.sc.T ^ 62 →
      Real.log (1 + NumberField.house (u : L)) ≤ (w816080.depth E.sc m).T ^ 2 := by
    intro u hu
    change Real.log (1 + NumberField.house (u : L)) ≤ E.sc.T ^ 2
    have w879478 : (100 : ℝ) ≤ E.sc.T := le_trans w610489 (le_trans (le_self_pow₀ (by linarith) (by omega))
      (w034648 (k + 1) (by omega)).2.1)
    have h0 : 0 ≤ NumberField.house (u : L) := NumberField.house_nonneg _
    have hpos : 0 < 1 + NumberField.house (u : L) := by linarith
    have w619322 : (1 : ℝ) ≤ E.sc.T ^ 62 := one_le_pow₀ w857782
    calc Real.log (1 + NumberField.house (u : L)) ≤ Real.log (E.sc.T ^ 63) := by
          apply Real.log_le_log hpos
          have : E.sc.T ^ 63 = E.sc.T * E.sc.T ^ 62 := by ring
          rw [this]; nlinarith
      _ = 63 * Real.log E.sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 63 * E.sc.T := by have := Real.log_le_sub_one_of_pos (by linarith : 0 < E.sc.T); linarith
      _ ≤ E.sc.T ^ 2 := by nlinarith
  have w032394 : 4 * E.sc.T ^ (-9 : ℤ) + 4 * E.sc.T ^ (-9 : ℤ) ≤ (E.Z ^ k)⁻¹ := by
    have w806963 : E.Z ^ (k + 1) ≤ E.sc.T := (w034648 (k + 1) (by omega)).2.1
    have w004267 : E.sc.T ≤ E.sc.T ^ 9 := by simpa using pow_le_pow_right₀ w857782 (show 1 ≤ 9 by norm_num)
    have hpos : 0 < E.sc.T ^ 9 := by positivity
    have w579332 : 0 < E.Z ^ k := pow_pos w019127 k
    rw [zpow_neg, zpow_ofNat, show 4 * (E.sc.T ^ 9)⁻¹ + 4 * (E.sc.T ^ 9)⁻¹ = 8 / E.sc.T ^ 9 by ring,
      div_le_iff₀ hpos, ← div_eq_inv_mul, le_div_iff₀ w579332]
    calc 8 * E.Z ^ k ≤ E.Z * E.Z ^ k := by nlinarith
      _ = E.Z ^ (k + 1) := by ring
      _ ≤ E.sc.T := w806963
      _ ≤ E.sc.T ^ 9 := w004267
  have w767005 : D.w165681 = 4 * E.sc.T ^ (-9 : ℤ) := rfl
  have w039175 : G.w165681 = 4 * E.sc.T ^ (-9 : ℤ) := rfl
  have w865502 : ∀ v', D.w696289.τ • v ≠ (D.cur.cN v' : 𝓞 L) := by
    intro v' h
    apply D.cur.w937919 v'
    rw [← h, hDF, w512329]
    exact Finset.mem_singleton_self _
  obtain ⟨V₁, hV₁, w668570, hx₁⟩ := w387576 v w735866
  have h1 := v705012.w196957.w413964 (D := D) v w865502 (w463900 v w735866) c₀
    (by rw [w512329, w331258, w355501, _root_.smul_zero, map_zero]; exact w961853) V₁ hV₁ w668570 _ hx₁
  obtain ⟨V₂, hV₂, w658671, hx₂⟩ := w387576 (ul c₀) (w115161 c₀)
  have h2 := v705012.w196957.w413964 (D := D) (ul c₀) (by rw [← w331258]; exact D.off c₀)
    (w463900 _ (w115161 c₀)) c₀ (by rw [w331258]) V₂ hV₂ w658671 _ hx₂
  rw [w355501, (show (E.w.w425505 1 (X x) fun o => (0 : 𝓞 L) * E.w.w623945 1 (X y) o) = X x by
    funext o j; simp [w251105, w909024]), Function.update_eq_self] at h2
  have w387189 : ∀ v', G.w696289.τ • v ≠ (G.cur.cN v' : 𝓞 L) := by
    intro v' h
    apply G.cur.w937919 v'
    rw [← h, w927910, w176743]
    exact Finset.mem_singleton_self _
  obtain ⟨V₃, hV₃, w896980, hx₃⟩ := w208213 v w735866
  have h3 := v705012.w196957.w413964 (D := G) v w387189 (w463900 v w735866) v₁'
    (by rw [w176743, w196684, w008799, MulSemiringAction.smul_one, map_one]; exact hv1) V₃ hV₃ w896980 _ hx₃
  obtain ⟨V₄, w103032, w129702, w198760⟩ := w208213 (w024310 v₁') (w462817 v₁')
  have h4 := v705012.w196957.w413964 (D := G) (w024310 v₁') (by rw [← w196684]; exact G.off v₁')
    (w463900 _ (w462817 v₁')) v₁' (by rw [w196684]) V₄ w103032 w129702 _ w198760
  rw [w008799] at h4
  refine ⟨?_, ?_⟩
  · calc _ ≤ _ := dist_triangle _ (D.v932159.v892529 (D.v749107 c₀)) _
      _ ≤ D.w165681 + D.w165681 := add_le_add (by rw [dist_comm]; exact h1) h2
      _ ≤ (E.Z ^ k)⁻¹ := by rw [w767005]; exact w032394
  · calc _ ≤ _ := dist_triangle _ (G.v932159.v892529 (G.v749107 v₁')) _
      _ ≤ G.w165681 + G.w165681 := add_le_add (by rw [dist_comm]; exact h3) h4
      _ ≤ (E.Z ^ k)⁻¹ := by rw [w039175]; exact w032394

end w920300.w541013.w155638

end

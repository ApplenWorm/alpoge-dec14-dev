module

public import P.M00699
public import P.M67811
public import P.M65956
public import P.M49644
public import P.M47732
public import P.M12658
public import P.M05506
public import P.M57399
public import P.M25890

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

theorem w044656 (hH : w416668) : ∃ w269188 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ, ∀ {B x w743383 Θ : ℝ} {w : w883580.w178017} {sc : w816080} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {θ : ℝ≥0} {K P : σ → w189047} {m e ex e₃ : ℕ} {D R o ε Λ e₀ U δ δ₁ : ℝ} (N : ℕ),
    1 ≤ x → w456370 ce c C₀ B x w743383 Θ sc h η (2 * Fintype.card σ) →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n → (e : ℝ) * Real.log 2 ≤ w743383 →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 → 0 ≤ ε → ε ≤ 1 / 2 →
    (∀ α, (K α).v364617 m 0 (w771498.w355499 η)) → (∀ α, (P α).v364617 m 0 (w771498.w355499 η)) →
    0 ≤ Λ → Λ ≤ Θ → 0 ≤ e₀ → e₀ ≤ sc.T ^ (-(1 / 2 : ℝ)) → ex ≤ e →
    3 * sc.n * Real.log sc.Y ≤ ex * Real.log 2 → Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    w045493 w sc h η σ θ K P e ex e₃ D R o ε (sc.T ^ (1 / 1000 : ℝ)) Λ e₀ (3 * sc.n * Real.log sc.Y) U δ δ₁ →
    ∃ v : w889322 w (Box fun _ : σ × Fin N => 2 ^ ex),
      v542217 v (Θ ^ 13 * Real.sqrt N)
        (N * (D - h * (∑ α, w189047.wt (w391350 θ K α) η m 0 (w771498.w355499 η)) * e * Real.log 2) +
          C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2))
        (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) ∧
      v974137 v (sc.T ^ (1 / 1000 : ℝ)) (Θ ^ 11 * N) (2 * N * e₀) ∧
      w648824.w974681 sc (w858600 h η fun p : σ × Fin N => P p.1) v (3 * sc.n * Real.log sc.Y) U δ ∧
      ∀ ζ : ∀ p : σ × Fin N, w551197 w sc (2 ^ e₃) (w858600 h η (fun p : σ × Fin N => P p.1) p),
        (∀ p, w648824.w464626 (ζ p)) →
        Le w961946 v (w889322.v361912 fun p => (ζ p).tow889322) (δ₁ * Real.sqrt (Fintype.card (σ × Fin N))) := by
  obtain ⟨cr, hdr⟩ := w833195 hH
  obtain ⟨w447326, w681129, hmid⟩ := w111914 cr
  obtain ⟨w308147, hfr⟩ := w938527 cr
  obtain ⟨w725714, w640217, w619423⟩ := w355900 hH cr
  obtain ⟨w561660, w643950, hcop⟩ := w008885.w514947 hH
  obtain ⟨w425516, w783697, C, w821773, hnum⟩ := w202097.w591917 cr
  obtain ⟨w634582, w793076, hsup⟩ := w954998 hH
  obtain ⟨w924525, hfac⟩ := w707852 0
  refine ⟨max (max (max w447326 w308147) (max w725714 w561660)) (max (max w425516 w634582) w924525),
    max (max (max w681129 cr) (max w640217 w643950)) (max w783697 w793076), C, w821773, ?_⟩
  intro ce hce
  simp only [max_le_iff] at hce
  obtain ⟨⟨⟨w009657, w462188⟩, w548485, w946513⟩, ⟨w054850, w405493⟩, w046044⟩ := hce
  obtain ⟨w335936, hM⟩ := hmid ce w009657
  obtain ⟨cF, hF⟩ := hfr ce w462188
  obtain ⟨w010438, hB⟩ := w619423 ce w548485
  obtain ⟨w591178, w222260⟩ := hcop ce w946513
  obtain ⟨cN, hN⟩ := hnum ce w054850
  obtain ⟨cS, hS⟩ := hsup ce w405493
  obtain ⟨w908345, w286934⟩ := hfac ce w046044
  refine ⟨max (max (max w335936 cF) (max w010438 w591178)) (max (max cN cS) w908345), ?_⟩
  intro B x w743383 Θ w sc h η σ _ _ _ θ K P m e ex e₃ D R o ε Λ e₀ U δ δ₁ N hx hst w721042 w315701 w221876 w199998 hD0 w398151
    w116903 w939206 hm he w522544 hδ1 w189869 w375702 hε0 w316566 hK hP w437587 w166211 w848723 w400071 hex hlo hN1 hN2 w415444
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans hst.w370779.w712866
  have hh : 0 < h := by linarith
  have hη : 0 < η := hst.w890138
  have w018422 : η ≤ 1 / 50 := hst.step.w536597.trans (by norm_num)
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hst.step.ge
  have hcard : Fintype.card (σ ⊕ σ) ≤ 2 * Fintype.card σ := by rw [Fintype.card_sum]; omega
  have sM := hst.mono (c' := w335936) (C₀' := w681129) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have sF := hst.mono (c' := cF) (C₀' := cr) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have w131807 := hst.mono (c' := w010438) (C₀' := w640217) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have w782478 := hst.mono (c' := w591178) (C₀' := w643950) hx (by simp [le_max_iff]) (by simp [le_max_iff]) hcard
  have w114542 := hst.mono (c' := cN) (C₀' := w783697) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have w763186 := hst.mono (c' := cS) (C₀' := w793076) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have w605006 := hst.mono (c' := w908345) (C₀' := 0) hx (by simp [le_max_iff]) (Nat.zero_le _) le_rfl
  obtain ⟨-, -, -, -, -, -, w080981, -⟩ := w286934 hx w605006
  set w229600 : σ ⊕ σ → w189047 := Sum.elim P (w391350 θ K) with w356814
  have w789912 : ∀ α, (w229600 α).v364617 m 0 (w771498.w355499 η) := by
    rintro (i | i)
    · exact hP i
    · exact w510600 θ hK i
  set W : σ → ℝ := fun i => w189047.wt (w391350 θ K i) η m 0 (w771498.w355499 η) with w347598
  have hW : ∀ i, 0 ≤ W i ∧ W i ≤ sc.n := by
    intro i
    obtain ⟨h0, h1⟩ := w574082 (P := w391350 θ K i) (m := m) hη (hst.step.w536597.trans (by norm_num))
      (w510600 θ hK i).2.1
    exact ⟨h0, h1.trans (by exact_mod_cast hm)⟩
  obtain ⟨w927043, w749457, w397916, w819298, w966448, w982345, w279674, w038220, w534548, w641264, w068881, w658883, w646896, w698556, w690835, w374611, w248284, w798098,
    w673129, w355728, w118055⟩ := hN (W := W) hx w114542 hD0 w398151 w116903 w939206 hε0 w316566 w437587 w166211 hex hlo he hN1 hN2 hW
  obtain ⟨s, w841097, w847363, w974735⟩ := w202097.w311630 w415444 N
  have w101576 : w743383 ≤ Θ := hst.w183412
  have w667311 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w822857 : (ex : ℝ) * Real.log 2 ≤ e * Real.log 2 := by
    have : (ex : ℝ) ≤ e := by exact_mod_cast hex
    exact mul_le_mul_of_nonneg_right this w667311.le
  have w203211 : ∀ k : ℕ, Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
    intro k; push_cast; exact Real.log_pow 2 k
  have w142431 : ∀ α, Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) α : ℕ) : ℝ) ≤ e * Real.log 2 := by
    rintro (i | i)
    · simp only [Sum.elim_inl]; rw [w203211]; linarith
    · simp only [Sum.elim_inr]; rw [w203211]
  have w193780 : Θ ^ 2 ≤ (N : ℝ) := (pow_le_pow_right₀ w650868 (by norm_num)).trans hN1
  obtain ⟨w775088, w752278, w657017⟩ := w222260 N hx w782478 hm w789912 (fun α => (w142431 α).trans (he.trans w101576)) w221876 w199998 hD0
    w398151 w116903 w939206 hε0 (by linarith) w193780 hN2 s
  obtain ⟨hsupp, -⟩ := hS (U := sc.T / 4) hx w763186 hm le_rfl
  have w365556 : ∀ α, Nonempty (w.w514595 sc (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) α)
      ((w229600 α).w321324 h η)) := by
    intro α
    refine (hsupp (w229600 α) (w789912 α)).1 _ ?_ ?_
    · rcases α with i | i
      · simp only [Sum.elim_inl]; rw [w203211]; exact hlo
      · simp only [Sum.elim_inr]; rw [w203211]; linarith
    · linarith [w142431 α]
  let J : ∀ α, w.w514595 sc (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) α) (w858600 h η w229600 α) :=
    fun α => (w365556 α).some
  have hcell : ∀ i : σ, ∃ ζ : w551197 w sc (2 ^ (5 * sc.n)) ((w391350 θ K i).w321324 h η), w648824.w464626 ζ := by
    intro i
    refine (hsupp _ (w510600 θ hK i)).2 _ ?_ ?_
    · rw [w203211]; push_cast; exact le_rfl
    · rw [w203211]; push_cast; exact w749457
  set G := w920300.w502244.w763012.w827927 hh hη w018422 0 (w771498.w355499 η) with hG
  have hβ : G.β = h := by simp [hG, w920300.w502244.w763012.w827927]
  have w160648 := hM (M := 2 * Fintype.card σ) (z := e * Real.log 2) hh hη w018422 hx sM w397916 he w819298
  have hE : ∀ α, 3 * sc.n * Real.log sc.Y ≤ ((Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ∧
      ((Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ≤ e * Real.log 2 := by
    rintro (i | i)
    · exact ⟨hlo, w822857⟩
    · exact ⟨hlo.trans w822857, le_rfl⟩
  have w574181 : (Fintype.card (σ ⊕ σ) : ℝ) ≤ Θ := (Nat.cast_le.mpr hcard).trans hst.step.names
  obtain ⟨Ω, w617340⟩ := hF (σ := σ ⊕ σ) (P := w229600) (N := N) (e := Sum.elim (fun _ : σ => ex) (fun _ : σ => e))
    (z := e * Real.log 2) hh hη w018422 hx sF hm w789912 w574181 hE w966448 w982345
  have w880555 : (fun α : σ ⊕ σ => 2 ^ (Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α)) =
      Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) := by
    funext α; rcases α with i | i <;> rfl
  rw [w880555] at w617340
  obtain ⟨hB1, w347809, w789047⟩ := hB (w := w) (σ := σ ⊕ σ) (P := w229600) (e := Sum.elim (fun _ : σ => ex) (fun _ : σ => e))
    (z := e * Real.log 2) hx w131807 hm w789912 he hE
  have hI : w595660 w.A := fun ℓ _ _ hx hx' => w153343 w.exact ℓ hx hx'
  have hsum : ∑ i : σ, w920300.w942090 sc.n (w858600 h η w229600 (Sum.inr i)) *
        (Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (Sum.inr i) : ℕ) : ℝ) -
          Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * cr + 1) * Real.log (G.β * sc.T)) =
      ∑ i, h * W i * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) -
        (2 * cr + 1) * Real.log (h * sc.T)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : w920300.w942090 sc.n (w858600 h η w229600 (Sum.inr i)) = h * W i := w196293 hh hη hm (w510600 θ hK i)
    rw [h1, hβ]
    simp only [Sum.elim_inr]
    rw [w203211 e]
  obtain ⟨w856897, _, y', -, -, w584661, w768060, w051277, w226696⟩ := hdr w hI sc G Θ (e * Real.log 2) w160648 σ σ N
    (w858600 h η w229600) (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)) Ω w617340 J
    (fun α => 2 ^ (Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α + 2 * sc.n))
    (by intro α; rw [hβ]; rcases α with i | i
        · exact hB1 (Sum.inl i)
        · exact hB1 (Sum.inr i))
    (by intro α; rcases α with i | i
        · exact w347809 (Sum.inl i)
        · exact w347809 (Sum.inr i))
    (by intro α Q _ h1 h2; rcases α with i | i
        · exact w789047 (Sum.inl i) Q h1 h2
        · exact w789047 (Sum.inr i) Q h1 h2)
    (fun _ : σ => 2 ^ (5 * sc.n)) (fun _ => w279674) (fun _ => by rw [hβ]; exact w038220)
    (fun i => (hcell i).choose) (fun i X hX => (hcell i).choose_spec.w803044 X hX)
    (w008885.w545507 N s.y) (Θ ^ 3 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) (ε + η)
    (fun X hX => ⟨w775088 X hX, w752278 J X hX⟩) w534548 w641264 (by positivity) (by rw [hβ]; exact w068881)
    (by positivity) w658883 (by positivity) w646896 (h * sc.T ^ 2) sc.T sc.T⁻¹ w080981 w690835 (by rw [hβ]; exact w698556)
    (by
      show N * D + h - N * ∑ i : σ, w920300.w942090 sc.n (w858600 h η w229600 (Sum.inr i)) *
          (Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (Sum.inr i) : ℕ) : ℝ) -
            Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * cr + 1) * Real.log (G.β * sc.T)) +
          ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * G.β *
            (20 * (ε + η) * sc.n * (e * Real.log 2) ^ 2 + 10 / (e * Real.log 2)) ≤ h * sc.T ^ 2 / 10 ^ 9
      rw [hsum, hβ]
      exact w374611)
  refine ⟨y', ?_, ?_, ?_, ?_⟩
  · refine w975957 w584661 w673129 ?_ w118055
    show N * D + h - N * ∑ i : σ, w920300.w942090 sc.n (w858600 h η w229600 (Sum.inr i)) *
        (Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (Sum.inr i) : ℕ) : ℝ) -
          Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * cr + 1) * Real.log (G.β * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * G.β *
          (20 * (ε + η) * sc.n * (e * Real.log 2) ^ 2 + 10 / (e * Real.log 2)) +
        sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ _
    rw [hsum, hβ]
    exact w355728
  · have h1 := w768060 _ _ _ (w657017 _ _ _ w841097) w248284
    refine w132258 h1 w798098 ?_
    have : (0 : ℝ) ≤ N * e₀ := by positivity
    linarith
  · intro Q _ hQ w757490 w370980
    have h1 := w051277 _ _ (w847363 Q hQ w757490 w370980)
    rw [Fintype.card_prod, Fintype.card_fin]
    exact h1
  · intro ζ hζ
    have h1 := w226696 _ (fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)) _ (w974735 ζ hζ)
    rw [Fintype.card_prod, Fintype.card_fin]
    have hact : (w961946 (Q := fun _ : σ × Fin N => 2 ^ ex) (q := fun _ : σ × Fin N => 2 ^ e₃)) =
        w603319 (fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)) := by
      funext X d k
      simp [w603319, w961946]
    rw [hact]
    exact h1

end w920300.v468098.w167928

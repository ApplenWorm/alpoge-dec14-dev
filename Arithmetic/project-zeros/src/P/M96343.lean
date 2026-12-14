module

public import P.M49644
public import P.M97561
public import P.M78387
public import P.M47732
public import P.M34466
public import P.M52606
public import P.M75739
public import P.M25890
public import P.M52460

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

theorem w955424 (hH : w416668) : ∃ w269188 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ, ∀ {B x w743383 Θ : ℝ} {w : w883580.w178017} {sc : w816080} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → w189047} {m e : ℕ} {f : σ → ℕ} {D R o ε : ℝ} (N : ℕ),
    1 ≤ x → w456370 ce c C₀ B x w743383 Θ sc h η (Fintype.card σ) →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n →
    (e : ℝ) * Real.log 2 ≤ w743383 → 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 → 0 ≤ ε → ε ≤ 1 / 2 →
    (∀ α, (P α).v364617 m 0 (w771498.w355499 η)) → (∀ α, 5 * sc.n ≤ f α) → (∀ α, f α + 2 * sc.n ≤ e) →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    v568754 w sc h η P (fun _ : σ => 2 ^ e) D R o ε →
    Nonempty (v568754 w sc h η (fun p : σ × Fin N => P p.1) (fun p : σ × Fin N => 2 ^ f p.1)
      (N * (D - h * (∑ α, w189047.wt (P α) η m 0 (w771498.w355499 η) * ((e : ℝ) - f α)) * Real.log 2) +
        C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2))
      (Θ ^ 13 * Real.sqrt N) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (ε + 2 * η)) := by
  obtain ⟨cr, w877478⟩ := w493386 hH
  obtain ⟨w447326, w681129, hmid⟩ := w111914 cr
  obtain ⟨w308147, hfr⟩ := w938527 cr
  obtain ⟨w725714, w640217, w619423⟩ := w355900 hH cr
  obtain ⟨w561660, w643950, hcop⟩ := w008885.w514947 hH
  obtain ⟨w425516, w783697, C, w821773, hnum⟩ := w409622.w150906 cr
  obtain ⟨w634582, w793076, hsup⟩ := w954998 hH
  refine ⟨max (max (max w447326 w308147) (max w725714 w561660)) (max w425516 w634582),
    max (max (max w681129 cr) (max w640217 w643950)) (max w783697 w793076), C, w821773, ?_⟩
  intro ce hce
  simp only [max_le_iff] at hce
  obtain ⟨⟨⟨w009657, w462188⟩, w548485, w946513⟩, w054850, w405493⟩ := hce
  obtain ⟨w335936, hM⟩ := hmid ce w009657
  obtain ⟨cF, hF⟩ := hfr ce w462188
  obtain ⟨w010438, hB⟩ := w619423 ce w548485
  obtain ⟨w591178, w222260⟩ := hcop ce w946513
  obtain ⟨cN, hN⟩ := hnum ce w054850
  obtain ⟨cS, hS⟩ := hsup ce w405493
  refine ⟨max (max (max w335936 cF) (max w010438 w591178)) (max cN cS), ?_⟩
  intro B x w743383 Θ w sc h η σ _ _ _ P m e f D R o ε N hx hst w221876 w199998 hD0 w398151 w116903 w939206 hm he hlo hε0 w316566 hP
    w082648 hf2 hN1 hN2 s
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans hst.w370779.w712866
  have hh : 0 < h := by linarith
  have hη : 0 < η := hst.w890138
  have w018422 : η ≤ 1 / 50 := hst.step.w536597.trans (by norm_num)
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hst.step.ge
  have w101576 : w743383 ≤ Θ := hst.w183412
  have sM := hst.mono (c' := w335936) (C₀' := w681129) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have sF := hst.mono (c' := cF) (C₀' := cr) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have w131807 := hst.mono (c' := w010438) (C₀' := w640217) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have w782478 := hst.mono (c' := w591178) (C₀' := w643950) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have w114542 := hst.mono (c' := cN) (C₀' := w783697) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have w763186 := hst.mono (c' := cS) (C₀' := w793076) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  set W : σ → ℝ := fun α => w189047.wt (P α) η m 0 (w771498.w355499 η) with w347598
  have hW : ∀ α, 0 ≤ W α ∧ W α ≤ sc.n := by
    intro α
    obtain ⟨h0, h1⟩ := w574082 (P := P α) (m := m) hη (hst.step.w536597.trans (by norm_num)) (hP α).2.1
    exact ⟨h0, h1.trans (by exact_mod_cast hm)⟩
  obtain ⟨w927043, w749457, w397916, w819298, w966448, w982345, w279674, w038220, w534548, w641264, w068881, w658883, w646896, w673129, w355728, w118055, w252943⟩ :=
    hN (W := W) hx w114542 hD0 w398151 w116903 w939206 hε0 w316566 hlo he w082648 hf2 hN1 hN2 hW
  have w667311 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w203211 : ∀ k : ℕ, Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
    intro k; push_cast; exact Real.log_pow 2 k
  have hfe : ∀ α, (f α : ℝ) * Real.log 2 ≤ e * Real.log 2 := by
    intro α
    have : (f α : ℝ) ≤ e := by exact_mod_cast (le_trans (Nat.le_add_right _ _) (hf2 α))
    exact mul_le_mul_of_nonneg_right this w667311.le
  have w193780 : Θ ^ 2 ≤ (N : ℝ) := (pow_le_pow_right₀ w650868 (by norm_num)).trans hN1
  obtain ⟨w775088, w752278, -⟩ := w222260 N hx w782478 hm hP (fun _ => by rw [w203211]; linarith) w221876 w199998 hD0 w398151 w116903 w939206
    hε0 (by linarith) w193780 hN2 s
  obtain ⟨hsupp, -⟩ := hS (U := sc.T / 4) hx w763186 hm le_rfl
  have w365556 : ∀ α, Nonempty (w.w514595 sc (2 ^ e) ((P α).w321324 h η)) := by
    intro α
    refine (hsupp (P α) (hP α)).1 _ ?_ ?_
    · rw [w203211]; exact hlo
    · rw [w203211]; linarith
  let J : ∀ α, w.w514595 sc ((fun _ : σ => 2 ^ e) α) (w858600 h η P α) := fun α => (w365556 α).some
  have hcell : ∀ α, ∃ ζ : w551197 w sc (2 ^ f α) ((P α).w321324 h η), w648824.w464626 ζ := by
    intro α
    refine (hsupp _ (hP α)).2 _ ?_ ?_
    · rw [w203211]
      have : (5 * sc.n : ℝ) ≤ f α := by exact_mod_cast w082648 α
      push_cast
      exact mul_le_mul_of_nonneg_right this w667311.le
    · rw [w203211]; linarith [hfe α]
  set G := w920300.w502244.w763012.w827927 hh hη w018422 0 (w771498.w355499 η) with hG
  have hβ : G.β = h := by simp [hG, w920300.w502244.w763012.w827927]
  have w160648 := hM (M := Fintype.card σ) (z := e * Real.log 2) hh hη w018422 hx sM w397916 he w819298
  have hE : ∀ α : σ, 3 * sc.n * Real.log sc.Y ≤ (((fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ∧
      (((fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ≤ e * Real.log 2 := fun _ => ⟨hlo, le_rfl⟩
  obtain ⟨Ω, w617340⟩ := hF (σ := σ) (P := P) (N := N) (e := fun _ : σ => e) (z := e * Real.log 2) hh hη w018422 hx sF hm
    hP hst.step.names hE w966448 w982345
  obtain ⟨hB1, w347809, w789047⟩ := hB (w := w) (σ := σ) (P := P) (e := fun _ : σ => e) (z := e * Real.log 2) hx w131807 hm hP
    he hE
  have hI : w595660 w.A := fun ℓ _ _ hx hx' => w153343 w.exact ℓ hx hx'
  obtain ⟨w856897, _, -, -, -, w512847⟩ := w877478 w hI sc G Θ (e * Real.log 2) w160648 σ N (w858600 h η P) (fun _ : σ => 2 ^ e) Ω w617340
    J (fun _ : σ => 2 ^ (e + 2 * sc.n)) (fun α => by rw [hβ]; exact hB1 α) (fun α => w347809 α)
    (fun α Q _ h1 h2 => w789047 α Q h1 h2) Finset.univ (fun α => 2 ^ f α) (fun α _ => w279674 α)
    (fun α _ => by rw [hβ]; exact w038220 α) (fun α _ => (hcell α).choose)
    (fun α _ X hX => (hcell α).choose_spec.w803044 X hX)
    (w008885.w545507 N s.y) (Θ ^ 3 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) (ε + η)
    (fun X hX => ⟨w775088 X hX, w752278 J X hX⟩) w534548 w641264 (by positivity) (by rw [hβ]; exact w068881)
    (by positivity) w658883 (by positivity) w646896
  obtain ⟨st⟩ := w409622.w231816 (w := w) (sc := sc) (h := h) (η := η) (P := P) J
    (fun α _ => (hcell α).choose) (fun α _ => (hcell α).choose_spec) _ w512847
    (ε' := ε + 2 * η) (by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right w252943 (Real.sqrt_nonneg _))
  have hsum : ∑ α ∈ Finset.univ, w920300.w942090 sc.n (w858600 h η P α) *
        (Real.log (((fun _ : σ => 2 ^ e) α : ℕ) : ℝ) - Real.log (((fun α => 2 ^ f α) α : ℕ) : ℝ) -
          (2 * cr + 1) * Real.log (G.β * sc.T)) =
      ∑ α, h * W α * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) - (2 * cr + 1) * Real.log (h * sc.T)) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    have h1 : w920300.w942090 sc.n (w858600 h η P α) = h * W α := w196293 hh hη hm (hP α)
    rw [h1, hβ, w203211 e]
  obtain ⟨st', -⟩ := v568754.mono (D' := N * (D - h * (∑ α, w189047.wt (P α) η m 0 (w771498.w355499 η) * ((e : ℝ) - f α)) *
      Real.log 2) + C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2))
    (R' := Θ ^ 13 * Real.sqrt N) (o' := Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (ε' := ε + 2 * η)
    (by
      show N * D + h - N * ∑ α ∈ Finset.univ, w920300.w942090 sc.n (w858600 h η P α) *
          (Real.log (((fun _ : σ => 2 ^ e) α : ℕ) : ℝ) - Real.log (((fun α => 2 ^ f α) α : ℕ) : ℝ) -
            (2 * cr + 1) * Real.log (G.β * sc.T)) +
          ((Fintype.card σ * N : ℕ) : ℝ) * G.β *
            (20 * (ε + η) * sc.n * (e * Real.log 2) ^ 2 + 10 / (e * Real.log 2)) ≤ _
      rw [hsum, hβ]
      exact w355728)
    w673129 w118055 le_rfl st
  exact ⟨st'⟩

end w920300.v468098.w167928

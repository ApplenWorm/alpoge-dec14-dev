module
public import P.M23309
public import P.M53298

@[expose] public section

noncomputable section
namespace w439130.V.v285448
open w439130 w357961.w560388.w846893

theorem w579604 (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {a b : ℝ} (h : a ≤ b) :
    w271546 p dep K ω a ≤ w271546 p dep K ω b := by
  intro f hf
  rw [w271546, MvPolynomial.mem_restrictSupport_iff] at hf ⊢
  exact fun m hm => (show v957260 p ω m ≤ a from hf hm).trans h

theorem w826001 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k k' : ℕ} (hk : k ≤ k')
    (r : w300491 p κ (v129527 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → v129527 K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ U j := by
  have hk' : (k : ℝ) ≤ k' := Nat.cast_le.2 hk
  have h0 : w783971 p K n k r ≤ w783971 p K n k' r :=
    Submodule.map_mono (inf_le_inf_left _ (w579604 p _ K 1 hk'))
  intro j
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf_right _ (w579604 p _ K 1 hk'))
      (iInf_mono fun f => Submodule.mul_le.2 fun a ha b hb =>
        Submodule.mul_mem_mul (sup_le_sup (sup_le_sup le_rfl h0) ih ha) (w579604 p _ K 1 hk' hb)))

theorem w487016 {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k k' J₀ Q : ℕ} (hk : 0 < k)
    (w058584 : k ≤ k') (h : w763284 d ι κ n s k' J₀ Q) : w763284 d ι κ n s k J₀ Q := by
  intro F _ _ hF J z ρ u g τ γ M w513829 hD hz hρ hu hM hMk
  have hk' : (k : ℝ) ≤ k' := Nat.cast_le.2 w058584
  have w632629 : 0 ≤ J := le_trans (Nat.cast_nonneg _) w513829
  have hinv : 1 / (k' : ℝ) ≤ 1 / k := one_div_le_one_div_of_le (Nat.cast_pos.2 hk) hk'
  obtain ⟨p, hp, σ, h1, h2, h3, h4⟩ := h F hF J z ρ u g τ γ M w513829 hD hz
    (fun i => ⟨(hρ i).1.trans w058584, (hρ i).2⟩)
    (fun j hj => ⟨(hu j hj).1.trans w058584, (hu j hj).2.1, (hu j hj).2.2.1,
      le_trans (by linarith) (hu j hj).2.2.2⟩)
    hM (hMk.trans (mul_le_mul_of_nonneg_right hk' w632629))
  exact ⟨p, hp, σ, h1, lt_of_le_of_lt w058584 h2, h3, fun G hG => h4 G (w826001 w058584 _ _ _ _ s hG)⟩

theorem w727296 {w468242 w949398 : ℕ → ℕ} (hM : v700657) (hC : w574104 w468242) (hO : w872128 w949398) :
    w922935 := by
  intro d ι κ _ _ n s k hn hk
  obtain ⟨m, hm⟩ : ∃ m, m = max k (max (Fintype.card ι) (max (Fintype.card κ) (max d (max n s)))) := ⟨_, rfl⟩
  have w815056 : k ≤ m := by omega
  have w730015 : Fintype.card ι ≤ m := by omega
  have w428159 : Fintype.card κ ≤ m := by omega
  have hdm : d ≤ m := by omega
  have hnm : n ≤ m := by omega
  have w387345 : s ≤ m := by omega
  have hsq : m * m ≤ w949398 m := by rw [← sq]; exact hO.1 m
  have w217731 : m ≤ w949398 m := le_trans (Nat.le_mul_of_pos_left m (by omega)) hsq
  obtain ⟨𝒯, hT, h⟩ := hC (ι × Fin d) (κ × Fin d) Unit n s (w949398 m)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul w730015 hdm).trans hsq)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul w428159 hdm).trans hsq)
    (by rw [Fintype.card_unit]; omega) hn (hnm.trans w217731) (w387345.trans w217731)
  obtain ⟨J₀, Q, hH⟩ := w019570 hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, w487016 hk w815056 (hO.2 d ι κ n s m _ _ w730015 w428159 hdm hn hnm w387345 (h J₀ Q hH))⟩

end w439130.V.v285448

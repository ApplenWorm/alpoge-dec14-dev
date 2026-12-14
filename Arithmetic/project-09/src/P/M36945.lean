module
public import P.M48907

@[expose] public section

noncomputable section
namespace w439130.V.w564828.w772755.w243684
open Filter Matrix w439130.V.w564828 w439130.V.w564828.v786994 w439130.V.w564828.v131027

theorem w083482 {r : ℕ} (w : AbsoluteValue ℚ ℝ) (N : Matrix (Fin r) (Fin r) ℚ) {B : ℝ}
    (hB : ∀ b c, w (N b c) ≤ B) : w N.det ≤ w542240 w (r.factorial : ℝ) * B ^ r := by
  have w220495 : ∀ σ : Equiv.Perm (Fin r), w (Equiv.Perm.sign σ • ∏ i, N (σ i) i) ≤ B ^ r := by
    intro σ
    have h1 : w (Equiv.Perm.sign σ • ∏ i, N (σ i) i) = w (∏ i, N (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [h1, map_prod]
    calc ∏ i, w (N (σ i) i) ≤ ∏ _i : Fin r, B :=
          Finset.prod_le_prod₀ (fun i _ => w.nonneg _) (fun i _ => hB _ _)
      _ = B ^ r := by simp
  rw [Matrix.det_apply]
  unfold w542240
  split_ifs with hna
  · have w713276 : (Finset.univ : Finset (Equiv.Perm (Fin r))).Nonempty := Finset.univ_nonempty
    rw [one_mul]
    exact (hna.apply_sum_le_sup w713276).trans (Finset.sup'_le w713276 _ fun σ _ => w220495 σ)
  · calc w (∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i, N (σ i) i)
        ≤ ∑ σ : Equiv.Perm (Fin r), w (Equiv.Perm.sign σ • ∏ i, N (σ i) i) := w.sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin r), B ^ r := Finset.sum_le_sum fun σ _ => w220495 σ
      _ = (r.factorial : ℝ) * B ^ r := by simp [Fintype.card_perm]

theorem w587092 (w : AbsoluteValue ℚ ℝ) (r : ℕ) : 0 ≤ w542240 w (r.factorial : ℝ) := by
  unfold w542240
  split_ifs <;> positivity

theorem w252979 (𝒮 : w192698) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : 0 ≤ bound 𝒮 μ i w := by
  cases w <;> simp [bound, Real.exp_nonneg]

theorem w157998 (w683356 : w110534) {𝒮 : w192698} (X : w156643 𝒮) (Φ : Finset X.K) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (e : Matrix (Fin r) (Fin r) 𝒮.𝔸.L) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes)
    (w557112 : 𝒮.𝔸.val i e.det = (e.map (𝒮.𝔸.val i)).det)
    (hmul : ∀ f ∈ Φ, ∀ c, 𝒮.𝔸.val i ((e *ᵥ X.w628129 v f) c) =
      ∑ a, 𝒮.𝔸.val i (e c a) * 𝒮.𝔸.val i (X.w628129 v f a))
    (w968821 : ∀ f ∈ Φ, X.w806907 i w f → ∀ c, w440787 w (𝒮.𝔸.val i ((e *ᵥ X.w628129 v f) c)) ≤ bound 𝒮 (-μ) i w) :
    w440787 w (𝒮.𝔸.val i e.det) * v542752 (v485645 w) (w581994 X Φ (w380655 X v) i w) ≤
      w542240 (v485645 w) (r.factorial : ℝ) * bound 𝒮 (-μ) i w ^ r * 1 := by
  have hw : ∀ x, w440787 w x = v485645 w x := fun x => (w683356.1 w x).symm
  have hB0 := w252979 𝒮 (-μ) i w
  have hR : 0 ≤ w542240 (v485645 w) (r.factorial : ℝ) * bound 𝒮 (-μ) i w ^ r :=
    mul_nonneg (w587092 _ r) (pow_nonneg hB0 r)
  rw [mul_one, w557112, hw, v542752, Real.mul_iSup_of_nonneg ((v485645 w).nonneg _)]
  refine Real.iSup_le (fun f => ?_) hR
  by_cases w264725 : ∀ b, X.w806907 i w (f b).1
  · have hM : (Matrix.of fun b a => w581994 X Φ (w380655 X v) i w (f b) a) * (e.map (𝒮.𝔸.val i)).transpose =
        Matrix.of fun b c => 𝒮.𝔸.val i ((e *ᵥ X.w628129 v (f b).1) c) := by
      ext b c
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.map_apply, w581994,
        w264725 b, ↓reduceIte]
      rw [hmul _ (f b).2 c]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [← map_mul, show (e.map (𝒮.𝔸.val i)).det * (Matrix.of fun b a => w581994 X Φ (w380655 X v) i w (f b) a).det =
        ((Matrix.of fun b a => w581994 X Φ (w380655 X v) i w (f b) a) * (e.map (𝒮.𝔸.val i)).transpose).det by
      rw [Matrix.det_mul, Matrix.det_transpose, mul_comm], hM]
    refine w083482 (v485645 w) _ fun b c => ?_
    rw [Matrix.of_apply, ← hw]
    exact w968821 _ (f b).2 (w264725 b) c
  · obtain ⟨b, hb⟩ := not_forall.1 w264725
    have hz : (Matrix.of fun b a => w581994 X Φ (w380655 X v) i w (f b) a).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [w581994, hb]
    rw [hz, map_zero, mul_zero]
    exact hR

theorem w204477 (values : w189488) (w683356 : w110534) (w412403 : w205268) (sum : w625208) {𝒮 : w192698}
    (X : w156643 𝒮) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) (hΦ : X.w302273 Φ)
    (w573381 : X.w026923 v) (hs : X.w794445 Φ v μ) : X.w907786 Φ (X.w628129 v) ≤ r * μ := by
  obtain ⟨e, he, w968821⟩ := hs
  obtain ⟨-, -, -, -, -, hsum, -, w557112⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨w926297, hlim⟩ := w412403 𝒮 X Φ (Fin r) v r v hΦ w573381 w573381 rfl
  have hmul : ∀ᶠ i in 𝒮.U, ∀ f ∈ Φ, ∀ c, 𝒮.𝔸.val i ((e *ᵥ X.w628129 v f) c) =
      ∑ a, 𝒮.𝔸.val i (e c a) * 𝒮.𝔸.val i (X.w628129 v f a) := by
    refine (Filter.eventually_all_finset Φ).2 fun f _ => Filter.eventually_all.2 fun c => ?_
    filter_upwards [hsum (Fin r) Finset.univ (fun a => e c a * X.w628129 v f a),
      Filter.eventually_all.2 fun a => 𝒮.𝔸.val_mul (e c a) (X.w628129 v f a)] with i h1 h2
    rw [show (e *ᵥ X.w628129 v f) c = ∑ a ∈ Finset.univ, e c a * X.w628129 v f a from rfl, h1.1]
    exact Finset.sum_congr rfl fun a _ => h2 a
  have w800729 := Filter.eventually_all.2 w968821
  have key : X.w907786 Φ (X.w628129 v) + (r : ℝ) * (-μ) ≤ 0 := by
    refine sum 𝒮 (fun i w => v542752 (v485645 w) (w581994 X Φ (w380655 X v) i w)) (fun _ _ => 1)
      (X.w907786 Φ (X.w628129 v)) 0 (-μ) (r.factorial : ℝ) r e.det he ?_ hlim ?_
    · filter_upwards [w926297, hmul, w800729, w557112 (Fin r) e] with i hg hm hs hd
      refine ⟨hg.2, by simp, fun w => ⟨hg.1 w, one_pos, ?_⟩⟩
      refine w157998 w683356 X Φ v e μ i w hd hm fun f hf ha c => ?_
      have hb : bound 𝒮 (-μ) i w = w.elim (Real.exp (μ * 𝒮.J i)) fun _ => 1 := by
        cases w <;> simp [bound]
      rw [hb]
      exact hs c w f hf ha
    · simp
  linarith

end w439130.V.w564828.w772755.w243684

namespace w439130.V.w564828.w772755

theorem w034101 : w899545 := by
  intro values w683356 w412403 sum 𝒮 X Φ r v μ hΦ w573381 w968821 η hη
  let V : Set ℝ := {x | ∃ Φ', X.w302273 Φ' ∧ Φ ⊆ Φ' ∧ X.w907786 Φ' (X.w628129 v) = x}
  have w713276 : V.Nonempty := ⟨_, Φ, hΦ, subset_rfl, rfl⟩
  have hbdd : BddAbove V := ⟨r * μ, by
    rintro _ ⟨Φ', h1, h2, rfl⟩
    exact w243684.w204477 values w683356 w412403 sum X Φ' v μ h1 w573381 (w968821 Φ' h1 h2)⟩
  obtain ⟨_, ⟨Φ₁, h1, h2, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup w713276 (sub_lt_self (sSup V) hη)
  refine ⟨Φ₁, h1, h2, fun Φ' w860464 h2' => ?_⟩
  have : X.w907786 Φ' (X.w628129 v) ≤ sSup V := le_csSup hbdd ⟨Φ', w860464, h2.trans h2', rfl⟩
  linarith

end w439130.V.w564828.w772755

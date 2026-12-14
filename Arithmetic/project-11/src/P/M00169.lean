import P.M20350
import P.M09223

noncomputable section
namespace w403962.w089526
open w357961 w439130 w439130.E MvPolynomial

private theorem w615242 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a)
    (hak : a ≤ k) (hs : s ≤ k) :
    Fintype.card (w443265 ι φ s) ≤ (4 * s + 2) * a ∧
      Fintype.card (w866719 κ φ s) ≤ (4 * s + 2) * a ∧
      Fintype.card φ ≤ (4 * s + 2) * a ∧ (4 * s + 2) * a ≤ w871630 k := by
  have hk : 1 ≤ k := ha.trans_le hak
  have w809874 : k * k ≤ k ^ 8 := (sq k).symm.trans_le (Nat.pow_le_pow_right hk (by norm_num))
  have w058584 : k ≤ k * k := Nat.le_mul_self k
  have w963968 : s * Fintype.card φ ≤ s * a := Nat.mul_le_mul_left s hφ
  have hsa : s * a ≤ k * k := Nat.mul_le_mul hs hak
  have e : (4 * s + 2) * a = 4 * (s * a) + 2 * a := by ring
  simp only [w871630, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, e]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem w126023 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ)
    (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hn : 0 < n)
    (hnk : n ≤ k) (hs : s ≤ k)
    (hF : w157367 (w443265 ι φ s) (w866719 κ φ s) φ n s (w871630 k) J₀ Q) :
    v285448 ι κ φ n s k (max J₀ ((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2)) (Q + 1) := by
  intro J z ρ u g τ γ M w513829 hz hρ hu hM w354958
  obtain ⟨-, -, -, -, -, w058584, hk⟩ := w900454 hι hκ hφ hn hnk hs
  have hC : w949381.w776062 s k (Q + 1) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hJ' : (((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ J :=
    (Nat.cast_le.2 (le_max_right J₀ _)).trans w513829
  have w281186 : 0 < J := (Nat.cast_pos.2 (by positivity)).trans_le hJ'
  have w632629 : (J₀ : ℝ) ≤ w330807 k * J := by
    have h : (1 : ℝ) ≤ w330807 k := by unfold w330807; exact_mod_cast (by omega)
    exact ((Nat.cast_le.2 (le_max_left J₀ _)).trans w513829).trans (le_mul_of_one_le_left w281186.le h)
  obtain ⟨hτ', w618899, w646646, w138088⟩ := w594641 hι hκ hφ hn hnk hs w281186 hC hM w354958
  obtain ⟨q, hq, w780477, w423175, w264725⟩ := hF (w330807 k * J) (w495231 s)
    (fun j f => eval z (u j f)) g (w468229 n k τ u) (w172225 k γ) (w964840 s z u M)
    w632629 hτ' w618899 w646646 w138088
  obtain ⟨p, hp, w062196, hkp, w225853⟩ := w264725 (w797591 n k q J z u)
    (w706992 n k q J τ z u) (w290052 n k τ ρ u)
    (fun l => w163788 hι hκ hφ hn hnk hs hJ' le_rfl hC hq w423175 l)
    (fun i => w191178 hι hκ hφ hn hnk hs hJ' le_rfl hC hq w423175 i)
    (fun j hj f => w140996 z u hj f)
  refine ⟨p, hp, fun hd => w062196 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _),
    w058584.trans hkp, ?_⟩
  exact w695963 hι hκ hφ hn hnk hs w281186 hC p (fun h => w062196 (dvd_mul_of_dvd_left h _))
    w225853

theorem w213371 : w564828.w192611 := by
  intro B hF ι κ φ _ _ _ n s a k hι hκ hφ ha hak hn hnk hs
  obtain ⟨hι', hκ', hφ', w633556⟩ := w615242 (κ := κ) hι hκ hφ ha hak hs
  obtain ⟨-, -, -, hn', hs', -, hk⟩ :=
    w900454 (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk hs
  have h : B ((4 * s + 2) * a) s n (w871630 k) + 1 ≤
      (10 ^ 4 * k ^ 8 * (B ((4 * s + 2) * a) s n (w871630 k) + 1)) ^ 2 :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_self_pow two_ne_zero _)
  exact (w126023 ι κ φ n s k _ _ (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk hs
    (hF _ _ φ n s _ _ hι' hκ' hφ' (Nat.mul_pos (by omega) ha) w633556 hn hn' hs')).mono
    (max_le ((Nat.le_succ _).trans h) le_rfl) h

end w403962.w089526

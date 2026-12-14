module
public import P.M69478

@[expose] public section

namespace w439130.v262029.v131027

open w351061 w387988 NumberField Real Module UpperHalfPlane
open scoped MatrixGroups ModularForm Classical

namespace w306997

private def w008360 (m : ℕ) : ℕ := 2 ^ m

private lemma w908621 (m : ℕ) (h : 5 ≤ m) : 20 ≤ w008360 m :=
  (by norm_num : 20 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by norm_num) h)

private lemma w914192 : 20 ≤ w336002 := w908621 (2 ^ 160) (by norm_num)

private lemma w521467 {p : ℕ} (hp : p % 2 = 1) :
    ∃ n : ℕ, (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) ∧ 8 ∣ n + p := by
  rcases (by omega : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) with h | h | h | h
  · exact ⟨7, by omega, by omega⟩
  · exact ⟨13, by omega, by omega⟩
  · exact ⟨19, by omega, by omega⟩
  · exact ⟨1, by omega, by omega⟩

private lemma w092755 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    w242384 ρ J (fun y => φ y * c) x = w242384 ρ J φ x * c := by
  simp only [w242384, w849359, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end w306997

open w306997 in
theorem w457667 : w306997 := by
  intro w756604 w147444 w596324 w670835 w791746 w649938 w251088 w555251 w124840 w840653 w962825 w577424 hMod hInt w272167 w839021
    w900837 w176081 w969528 w711996 F _ _ W p hΔ hp w285666 w795580 hN
  have : Fact p.Prime := ⟨hp⟩
  have w739633 : 20 ≤ p := w914192.trans w285666
  have hodd : p % 2 = 1 := by
    rcases Nat.even_or_odd p with he | ho
    · rcases hp.eq_one_or_self_of_dvd 2 (even_iff_two_dvd.mp he) with h' | h' <;> omega
    · exact Nat.odd_iff.mp ho
  have h3 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  obtain ⟨n, hn, w730907⟩ := w521467 hodd
  set k : ℕ := if p % 3 = 2 then 2 else 10 with hk
  set s : ℕ := if p % 3 = 2 then 1 else 17 with hs
  have hType : w629690 p n s k := by
    refine ⟨hn, w730907, ?_⟩
    by_cases h : p % 3 = 2
    · exact Or.inl ⟨h, by simp [hs, h], by simp [hk, h]⟩
    · exact Or.inr ⟨by omega, by simp [hs, h], by simp [hk, h]⟩
  obtain ⟨κ, hκ⟩ := w962825 n hn
  obtain ⟨ρ, hρ⟩ := w577424 p (by omega)
  rcases w756604 w176081 w969528 w711996 w839021 hMod F W p n s k κ ρ hΔ w285666 w795580 hN hType hκ hρ with
    w740289 | ⟨ι, τ, μ, -, hμ, w713276⟩
  · exact Or.inl w740289
  right
  obtain ⟨J, L, _, _, _, w699161, z, hcyc, w513829, w119278, hz⟩ :=
    w147444 w900837 F W p n s k κ ρ ι τ μ hΔ w739633 hType hκ hρ hμ hN
  have w721131 : w531531 W p s k κ ρ J z := by
    refine ⟨w699161, τ, μ, ?_, hz⟩
    rw [w119278, w119278]
    exact hμ
  obtain ⟨x, hx⟩ : ∃ x, w242384 ρ J (w453003 κ τ) x ≠ 0 := by
    by_contra h
    push Not at h
    exact w713276 J w513829 (funext h)
  have hzx : z x ≠ 0 := by
    intro h0
    have h1 := hz x
    rw [h0, map_zero] at h1
    have h2 : w242384 ρ J (w349535 κ s τ) x = w242384 ρ J (w453003 κ τ) x * ModularForm.eta τ ^ s :=
      w092755 ρ J _ _ x
    rw [h2] at h1
    exact mul_ne_zero (pow_ne_zero _ hμ.1) (mul_ne_zero hx (pow_ne_zero _ (ModularForm.eta_ne_zero τ.2)))
      h1.symm
  have w674138 := w596324 hInt (w791746 hMod (w649938 hMod))
  have w926984 := w670835 hMod w272167 w839021 (w649938 hMod) w251088 w555251 w124840 w840653
  exact ⟨L, inferInstance, inferInstance, inferInstance, z x, hcyc, hzx,
    fun w => w674138 F W p n s k κ ρ J L z hΔ w739633 hType hκ hρ hcyc w721131 w x,
    fun σ => w926984 F W p n s k κ ρ J L z hΔ w285666 hType hκ hρ w721131 σ x⟩

end w439130.v262029.v131027

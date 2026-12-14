module

public import P.M66888
public import P.M75886

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : w441728 → w049791 → ℕ → Prop}

lemma w965624 (G₁ G : Type) [Fintype G₁] [Fintype G] : card (w580425 G₁ G) = 3 * (card G₁ * card G) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simp [v647467]
  ring

private lemma w679817 {D Q X X' H : Type} [Fintype X] [Fintype X'] [Fintype H] {w370372 s : ℕ}
    {π' : D → Equiv.Perm X'} (h : v735472 w370372 s π') (ε : X' × H ≃ X) {pm : Q → H → Equiv.Perm X'} (fl : Q → Equiv.Perm H)
    (w527694 : ∀ q u, pm q u = 1 ∨ ∃ i, pm q u = π' i) : v735472 (card H * w370372) s fun q => w313531 ε (pm q) (fl q) := by
  obtain ⟨Y, _, e, w604643, comm⟩ := h
  refine ⟨H × Y, inferInstance, ((Equiv.prodAssoc ..).trans
    ((Equiv.prodComm ..).trans (e.prodCongr (.refl _)))).trans ε, ?_, fun q => ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul_left _ w604643
  · have mem : ∀ u, pm q u ∈ w145145 e := fun u => by
      rcases w527694 q u with h | ⟨i, h⟩ <;> rw [h]
      exacts [one_mem _, comm i]
    choose σ v w573381 using fun u => w724078.1 (mem u)
    exact w724078.2 ⟨fun y => (fl q y.1, σ y.1 y.2), fun y => v y.1 y.2, fun y w => by simp [w573381]⟩

private lemma w413700 {x d h c t lam : ℕ} {g y Ψ w306442 Φ w974855 : ℝ} (hΨ : 0 ≤ Ψ) (hh : h ≤ 4 * d) (hx : x ≤ w974855)
    (hy0 : 0 ≤ y) (hy : y ≤ w974855) (hΦ : x * d * Ψ ≤ Φ) (ht : 6 * c ≤ t)
    (w795795 : g * w306442 ≤ (16 * lam + 2) * h * Ψ + c * x + c * y) :
    x * (3 * g) * w306442 ≤ (192 * lam + 24) * Φ + t * w974855 ^ 2 := by
  have hh' : (h : ℝ) ≤ 4 * d := by exact_mod_cast hh
  have ht' : (6 * c : ℝ) ≤ t := by exact_mod_cast ht
  have hX : 0 ≤ w974855 := hy0.trans hy
  calc x * (3 * g) * w306442 = 3 * x * (g * w306442) := by ring
    _ ≤ 3 * x * ((16 * lam + 2) * h * Ψ + c * x +           c * y) := by gcongr
    _ ≤ 3 * x * ((16 * lam + 2) * (4 * d) * Ψ + c           * w974855 + c * w974855) := by gcongr
    _ = (192 * lam + 24) * (x * d * Ψ) + 6 * c * (x         * w974855) := by ring
    _ ≤ (192 * lam + 24) * Φ + t * (w974855 * w974855) := by gcongr
    _ = (192 * lam + 24) * Φ + t * w974855 ^ 2 := by ring

lemma w573326 (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁] [Nonempty G]
    {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ v188849 k) {f₁ : G₁ → Equiv.Perm (v188849 k)}
    {fl : G → Equiv.Perm (v188849 k)} (hh : ∀ 𝓕 p j, hyp 𝓕 p j → w619460 𝓕 p j fl β ld)
    (hR : w056596 f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ t f, w359270 hyp D (w580425 G₁ G) 1 (192 * lam + 24) 1 c t f := by
  obtain ⟨c', h⟩ := w743637 D fl port hR c
  obtain ⟨t, hc, hd, h1⟩ : ∃ t, 6 * c' ≤ t ∧ 4 * card D ≤ t ∧ 1 ≤ t :=
    ⟨6 * c' + 4 * card D + 1, by omega, by omega, by omega⟩
  refine ⟨t, Module.finrank (ZMod 2) (v188849 k), fun 𝒜 nR N K w370372 s B w974855 Φ ok hy w815056 sd hΦ H => ?_⟩
  obtain ⟨X, _, _, π, Ψ, w273347, sym, state, w250974⟩ := H
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ := unfold sym (sd.w232403 (by omega))
  have hXB : card X ≤ B := by exact_mod_cast w273347.trans sd.nodes
  have w797592 := sd.w633090 h1
  have hσ : 𝒜.σ₁ ≤ B := by
    have hz : 0 < 𝒜.z := lt_of_lt_of_le two_pos 𝒜.hz.out
    exact (Nat.le_mul_of_pos_left _ hz).trans (by exact_mod_cast w797592.trans sd.nodes)
  have count : c' * (B + card X + 𝒜.σ₁) ≤ t * B :=
    calc c' * (B + card X + 𝒜.σ₁) ≤ c' * (6 * B) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * c' * B := by ring
      _ ≤ t * B := Nat.mul_le_mul_right _ hc
  obtain ⟨pm, w221757, w306442, w527694, state', w304610⟩ := h 𝒜 X X' π π' ε v nR N K B Ψ lift ok (by omega)
    (hh _ _ _ (hy _ (Nat.le_add_right _ _) (by omega))) state (sd.w476815 (by omega)) (w250974.trans hΦ)
    sd.w299399 (sd.w952150 (le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) count) (by omega))
  have w997379 : card (v188849 k) = 2 ^ k := by simp
  obtain ⟨Y, _, e, w604643, comm⟩ := w679817 sym' ε w221757 w527694
  refine ⟨X, _, ‹_›, _, w306442, by rwa [one_mul], ⟨Y, _, e, w604643.trans (Nat.mul_le_mul_right _ (by omega)), comm⟩,
    state'.mono (by omega) (by gcongr; omega) (Nat.add_le_add_left count _) (Nat.mul_le_mul_right _ (by omega))
      le_rfl, ?_⟩
  rw [w965624]
  push_cast
  exact w413700 state.v479103 (w997379 ▸ hk) w273347 (by positivity) w797592 w250974 hc w304610

end
end w357961.v810778.v900361

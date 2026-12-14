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

lemma w965624 (G₁ G : Type) [Fintype G₁] [Fintype G] :
    card (w580425 G₁ G) = 3 * (card G₁ * card G) := by
  simp only [Fintype.card_sigma, Fintype.card_fin]
  simp [v647467, Fintype.sum_sum_type] <;> ring

private lemma w679817 {D Q X X' H : Type} [Fintype X] [Fintype X'] [Fintype H] {w370372 s : ℕ}
    {π' : D → Equiv.Perm X'} (h : v735472 w370372 s π') (ε : X' × H ≃ X) {pm : Q → H → Equiv.Perm X'}
    (fl : Q → Equiv.Perm H) (w527694 : ∀ q u, pm q u = 1 ∨ ∃ i, pm q u = π' i) :
    v735472 (card H * w370372) s fun q => w313531 ε (pm q) (fl q) := by
  obtain ⟨Y, _, e, hY, hc⟩ := h
  refine ⟨H × Y, inferInstance, (Equiv.prodAssoc _ _ _).trans ((Equiv.prodComm _ _).trans
    ((e.prodCongr (Equiv.refl H)).trans ε)), by simpa using Nat.mul_le_mul_left _ hY,
    fun q => w724078.2 ?_⟩
  choose σ v w573381 using fun u => show ∃ σ, ∃ v : Y → v188849 s, ∀ y w,
      pm q u (e (y, w)) = e (σ y, w + v y) from (w527694 q u).elim
    (fun h1 => ⟨id, 0, by simp [h1]⟩) fun ⟨i, hi⟩ => by rw [hi]; exact w724078.1 (hc i)
  exact ⟨fun p => (fl q p.1, σ p.1 p.2), fun p => v p.1 p.2, fun ⟨u, y⟩ w => by simp [w573381]⟩

private lemma w413700 {x d h c t lam : ℕ} {g y Ψ w306442 Φ w974855 : ℝ} (hΨ : 0 ≤ Ψ) (hh : h ≤ 4 * d)
    (hx : x ≤ w974855) (hy0 : 0 ≤ y) (hy : y ≤ w974855) (hΦ : x * d * Ψ ≤ Φ) (ht : 6 * c ≤ t)
    (w795795 : g * w306442 ≤ (16 * lam + 2) * h * Ψ + c * x + c * y) :
    x * (3 * g) * w306442 ≤ (192 * lam + 24) * Φ + t * w974855 ^ 2 := by
  have hx0 : (0 : ℝ) ≤ x := x.cast_nonneg
  have h3 : (x : ℝ) * x ≤ w974855 ^ 2 := by nlinarith
  have h4 : (x : ℝ) * y ≤ w974855 ^ 2 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hh : (h : ℝ) ≤ 4 * d) (by positivity : (0 : ℝ) ≤ 16 * lam + 2)) hΨ
  calc (x : ℝ) * (3 * g) * w306442 = 3 * x * (g * w306442) := by ring
    _ ≤ 3 * x * ((16 * lam + 2) * (4 * d) * Ψ + c * x +           c * y) :=
      mul_le_mul_of_nonneg_left (w795795.trans (by linarith))     (by positivity)
    _ = (192 * lam + 24) * (x * d * Ψ) + 3 * c * (x * x)          + 3 * c * (x * y) := by ring
    _ ≤ (192 * lam + 24) * Φ + 3 * c * w974855 ^ 2 + 3 * c *      w974855 ^ 2 := by gcongr
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_right (by exact_mod_cast    ht : (6 * c : ℝ) ≤ t) (sq_nonneg w974855)]

lemma w573326 (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁]
    [Nonempty G] {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ v188849 k)
    {f₁ : G₁ → Equiv.Perm (v188849 k)} {fl : G → Equiv.Perm (v188849 k)}
    (hh : ∀ 𝓕 p j, hyp 𝓕 p j → w619460 𝓕 p j fl β ld) (hR : w056596 f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ t f, w359270 hyp D (w580425 G₁ G) 1 (192 * lam + 24) 1 c t f := by
  obtain ⟨c', hc'⟩ := w743637 D fl port hR c
  refine ⟨6 * c' + 4 * card D + 1, Module.finrank (ZMod 2) (v188849 k),
    fun 𝒜 nR N K w370372 s B w974855 Φ ok hy w815056 sd hΦ w603763 => ?_⟩
  obtain ⟨X, _, _, π, Ψ, w273347, sym, state, w250974⟩ := w603763
  have hXB : card X ≤ B := by exact_mod_cast w273347.trans sd.nodes
  have hσ : 𝒜.σ₁ ≤ B := by
    have h1 : 𝒜.z * 𝒜.σ₁ ≤ B := by exact_mod_cast (sd.w633090 (by omega)).trans sd.nodes
    nlinarith [𝒜.hz.out]
  have hH : card (v188849 k) ≤ 4 * card D := by simpa [v188849] using hk
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ :=
    unfold sym ((Nat.mul_le_mul_right w370372 (by omega)).trans_lt sd.w457248)
  obtain ⟨pm, w221757, w306442, w527694, st, w304610⟩ := hc' 𝒜 X X' π π' ε v nR N K B Ψ lift ok (by omega)
    (hh _ _ _ (hy _ (by omega) (by omega))) state (sd.w476815 (by omega)) (w250974.trans hΦ)
    sd.w299399 (sd.w952150 (by nlinarith) (by omega))
  obtain ⟨Y, _, e, hY, hc⟩ := w679817 sym' ε w221757 w527694
  refine ⟨X, _, ‹_›, fun q => w313531 ε (pm q) (w221757 q), w306442, by simpa using w273347,
    ⟨Y, _, e, hY.trans (Nat.mul_le_mul_right _ (by omega)), hc⟩,
    st.mono (by omega) (by gcongr; omega) (by nlinarith) (Nat.mul_le_mul_right _ (by omega)) le_rfl,
    ?_⟩
  simp only [w965624, Nat.cast_mul, Nat.cast_ofNat]
  exact w413700 state.v479103 hH w273347 (by positivity) (sd.w633090 (by omega)) w250974 (by omega) w304610

end
end w357961.v810778.v900361

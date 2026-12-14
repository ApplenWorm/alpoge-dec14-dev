module
public import P.M30898

@[expose] public section

noncomputable section
namespace w439130.v875870.w604267.w539281
open NumberField Module TopologicalSpace w439130.V w439130.V.w618655 w439130.V.w052580 w439130.v875870 w667230

theorem w968506 {τ R : Type} [CommRing R] {g g' : ℕ} {y : τ → R} {x : R} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem w568469 {τ R : Type} [CommRing R] {g : ℕ} (y : τ → R) (hg : 1 ≤ g) : w854558 g y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]
    exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
    simpa using Nat.one_le_two_pow

theorem w690460 {ι : Type} [Fintype ι] (b : ι → ℕ) : ∃ g, ∀ i, b i ≤ g :=
  ⟨Finset.univ.sup b, fun i ↦ Finset.le_sup (Finset.mem_univ i)⟩

theorem w550838 (hL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F) {N₁ N₂ : ℕ+}
    (h : N₁ ∣ N₂) : Real.log (w.bound N₁) ≤ Real.log (w.bound N₂) := by
  obtain ⟨c, rfl⟩ := h
  have h₁ := (hL F).2.1 w N₁ c
  have h₂ := ((hL F).2.1 w c N₁).1
  rw [h₁.2.1]
  exact Real.log_le_log (by linarith [h₁.1]) (le_mul_of_one_le_right (by linarith [h₁.1]) h₂)

theorem w956827 (hL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F) (N : ℕ+) (M : ℕ) :
    Real.log (w.bound (N ^ M)) = M * Real.log (w.bound N) := by
  have hpos : ∀ N' : ℕ+, 0 < w.bound N' := fun N' ↦ lt_of_lt_of_le one_pos ((hL F).2.1 w N' 1).1
  induction M with
  | zero =>
    have h := ((hL F).2.1 w 1 1).2.1
    rw [mul_one] at h
    have h1 : w.bound 1 = 1 := by
      have := hpos 1
      nlinarith
    simp [h1]
  | succ M ih =>
    rw [pow_succ, ((hL F).2.1 w _ _).2.1, Real.log_mul (hpos _).ne' (hpos _).ne', ih]
    push_cast
    ring

theorem w317131 (hL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F) {ι : Type}
    [Fintype ι] [DecidableEq ι] (M : ι → ℕ+) (i : ι) : w.bound (M i) ≤ w.bound (∏ j, M j) := by
  have hB := (hL F).2.1 w
  rw [← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ i), (hB _ _).2.1]
  have h1 := (hB (M i) 1).1
  have h2 := (hB (∏ j ∈ Finset.univ.erase i, M j) 1).1
  nlinarith

theorem w716970 (hL : w110534) (hW : w128115) {k : Type} [Field k] [NumberField k]
    {V : w667230 k} {q s : ℕ} (𝒜 : V.v420879 q s) (Y : V.X.IdealSheafData) (l : V.w793149) {n : ℕ}
    (h : Fin (q + 1) → Fin n → V.K) (hl : w722998 Y l) (hh : ∀ i, w085055 Y (𝒜.U i) (h i))
    (N : ℕ+) : ∃ N' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F) (w : w877358 F)
      (i : Fin (q + 1)), P.pt ∈ (𝒜.U i).1 → P.pt ∉ Y.support → (∀ j, w.norm (P.v080867 (𝒜.t i j)) ≤ w.bound N) →
        |l F P w + Real.log (⨆ j, w.norm (P.v080867 (h i j)))| ≤ Real.log (w.bound N') := by
  classical
  choose M hM using fun i ↦ hW k V Y l (𝒜.U i) n (h i) s (𝒜.t i) hl (hh i) (𝒜.w817967 i) N
  refine ⟨∏ i, M i, fun F _ _ _ P w i hU hY hb ↦ ?_⟩
  refine (hM i F P w hU hY hb).trans (Real.log_le_log ?_ (w317131 hL w M i))
  exact lt_of_lt_of_le one_pos ((hL F).2.1 w (M i) 1).1

theorem w352749 (hG : w463130) {k : Type} [Field k] [NumberField k] {V : w667230 k} {q s : ℕ} (𝒜 : V.v420879 q s)
    (Y : V.X.IdealSheafData) : ∃ (n : ℕ) (h : Fin (q + 1) → ℕ → V.K), (∀ a, ∀ i ≥ n, h a i = 0) ∧
      ∀ a, ∀ m ≥ n, w085055 Y (𝒜.U a) fun i : Fin m ↦ h a i := by
  choose n h h0 hgen using fun a ↦ (hG k V Y).2 (𝒜.U a)
  obtain ⟨n₀, hn₀⟩ := w690460 n
  exact ⟨n₀, h, fun a i hi ↦ h0 a i ((hn₀ a).trans hi), fun a m hm ↦ hgen a m ((hn₀ a).trans hm)⟩

end w439130.v875870.w604267.w539281

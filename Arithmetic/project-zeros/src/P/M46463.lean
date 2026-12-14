module

public import P.M88766
public import P.M32793
public import P.M26729
public import P.M62675

@[expose] public section

noncomputable section

open scoped BigOperators NNReal

namespace w920300

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w167969 (a₀ : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ≥0 := fun d μ =>
  if 0 < μ ∧ (d : ℝ) < f (Real.log (a₀ / μ)) then 1 else 0

def w342988 (a₀ : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) : w354910 L := fun τ => w167969 a₀ (f τ)

namespace w541013

variable (E : w541013 L)

def flat (a₀ : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) : w263970 L := fun τ j =>
  ⌊sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.w317654 j)⌋₊


section Block

variable {E} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}

structure w727536 (E : w541013 L) (a₀ : ℝ) (S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ) (n J : ℕ) : Prop where
  w643409 : 0 < a₀
  nonneg : ∀ k τ u, 0 ≤ S k τ u
  nat : ∀ k τ u, ∃ m : ℕ, S k τ u = m
  sum_le : ∀ τ u, ∑ k, S k τ u ≤ n
  w821279 : ∀ k k' τ u, k ≠ k' → S k τ u = 0 ∨ S k' τ u = 0
  w247121 : ∀ k, ∃ u₀ : ℝ, ∀ τ u, S k τ u ≠ 0 → u₀ ≤ u ∧ u ≤ u₀ + Real.log 2
  supp : ∀ k τ u, S k τ u ≠ 0 → E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.w368455 (E.w646443 - E.m₁)
  w162415 : ∀ τ, ∃ s : Finset ℝ, s.card ≤ J ∧
    ∀ k u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → S k τ u = S k τ u'

theorem w582901 {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (hf : ∀ τ u, 0 ≤ f τ u) (τ : L ≃ₐ[ℚ] L) {j : ℕ}
    {μ : ℝ} (hμ : μ ∈ E.w317654 j) : (E.flat a₀ f τ j : ℝ) ≤ f τ (Real.log (a₀ / μ)) :=
  w716291.w914912 hf τ hμ

theorem w330948 {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (w083233 : ∀ τ u, ∃ m : ℕ, f τ u = m) {τ : L ≃ₐ[ℚ] L}
    {j : ℕ} {μ : ℝ} (hμ : μ ∈ E.w317654 j)
    (hc : ∀ μ' ∈ E.w317654 j, f τ (Real.log (a₀ / μ')) = f τ (Real.log (a₀ / μ))) :
    (E.flat a₀ f τ j : ℝ) = f τ (Real.log (a₀ / μ)) :=
  w716291.w914451 w083233 hμ hc

theorem w231238 (h : w727536 E a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : E.flat a₀ (S k) τ j ≤ n := by
  have h1 := w582901 (a₀ := a₀) (h.nonneg k) τ (w716291.w416854 E j)
  have h2 : S k τ (Real.log (a₀ / (E.w368455 j * Real.exp E.w348346))) ≤ n :=
    le_trans (Finset.single_le_sum (f := fun k => S k τ (Real.log (a₀ / (E.w368455 j * Real.exp E.w348346))))
      (fun k _ => h.nonneg k τ _) (Finset.mem_univ k)) (h.sum_le τ _)
  exact_mod_cast h1.trans h2

theorem w134662 (h : w727536 E a₀ S n J) {k : κ} {σ : L ≃ₐ[ℚ] L} {i : ℕ}
    (w713276 : E.flat a₀ (S k) σ i ≠ 0) :
    S k σ (Real.log a₀ - Real.log E.g.β - i * E.N₁ * E.g.η - E.w348346) ≠ 0 := by
  have h1 := w582901 (a₀ := a₀) (h.nonneg k) σ (w716291.w416854 E i)
  rw [w716291.w519549 E h.w643409] at h1
  have h2 : (1 : ℝ) ≤ E.flat a₀ (S k) σ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 w713276
  intro h0
  rw [h0] at h1
  linarith

theorem w095696 (h : w727536 E a₀ S n J) (k : κ) {σ σ' : L ≃ₐ[ℚ] L} {i i' : ℕ}
    (hx : E.flat a₀ (S k) σ i ≠ 0) (hx' : E.flat a₀ (S k) σ' i' ≠ 0) (hii : i' + E.m₁ ≤ i) : False := by
  obtain ⟨u₀, w407711⟩ := h.w247121 k
  have A := w407711 σ _ (w134662 h hx)
  have B := w407711 σ' _ (w134662 h hx')
  have w460004 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.w982104
  have hP : Real.log 2 < Real.log E.P := Real.log_lt_log (by norm_num) (by linarith)
  have w113729 : ((E.N₁ : ℝ) * E.m₁ * E.g.η) = Real.log E.P := E.w484530
  have hii' : ((i' : ℝ) + E.m₁) ≤ i := by exact_mod_cast hii
  have hN : (0 : ℝ) ≤ E.N₁ * E.g.η := mul_nonneg (Nat.cast_nonneg _) E.g.w890138.le
  have : ((i' : ℝ) + E.m₁) * (E.N₁ * E.g.η) ≤ i * (E.N₁ * E.g.η) := mul_le_mul_of_nonneg_right hii' hN
  nlinarith

theorem w283400 (h : w727536 E a₀ S n J) (k : κ) {x x' : (L ≃ₐ[ℚ] L) × ℕ} (hx : E.flat a₀ (S k) x.1 x.2 ≠ 0)
    (hx' : E.flat a₀ (S k) x'.1 x'.2 ≠ 0) (ht : E.w889942 x = E.w889942 x') : x = x' := by
  obtain ⟨τ, j⟩ := x
  obtain ⟨τ', j'⟩ := x'
  simp only [w889942, Prod.mk.injEq] at ht
  obtain ⟨h1, h2⟩ := ht
  generalize hq : (E.w646443 - 1 - j) / E.m₁ = q at h1 h2
  generalize hq' : (E.w646443 - 1 - j') / E.m₁ = q' at h1 h2
  rcases lt_trichotomy q q' with hlt | heq | hgt
  · exfalso
    have := Nat.mul_le_mul_right E.m₁ (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    exact w095696 h k hx hx' (by omega)
  · subst heq
    have hj : j = j' := by omega
    subst hj
    rw [mul_left_cancel h1]
  · exfalso
    have := Nat.mul_le_mul_right E.m₁ (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_mul] at this
    exact w095696 h k hx' hx (by omega)

open Classical in
theorem w682321 (h : w727536 E a₀ S n J) {M : ℝ}
    (hM : ∀ τ u, ∑ i ∈ Finset.range (E.w646443 + 1), ∑ k, S k (E.w196953 ^ i * τ) (u + i * Real.log E.P) ≤ M)
    (t : (L ≃ₐ[ℚ] L) × ℕ) :
    ∑ k, ∑ x ∈ (Finset.univ ×ˢ Finset.range E.w646443).filter (fun x => E.w889942 x = t),
      (E.flat a₀ (S k) x.1 x.2 : ℝ) ≤ M := by
  set F := (Finset.univ ×ˢ Finset.range E.w646443).filter (fun x => E.w889942 x = t) with hF
  set u := Real.log a₀ - Real.log E.g.β - t.2 * E.N₁ * E.g.η - E.w348346 with hu
  let q : (L ≃ₐ[ℚ] L) × ℕ → ℕ := fun x => (E.w646443 - 1 - x.2) / E.m₁
  have key : ∀ x ∈ F, x.1 = E.w196953 ^ q x * t.1 ∧ x.2 + q x * E.m₁ = t.2 := by
    intro x hx
    have ht := (Finset.mem_filter.1 hx).2
    simp only [w889942, Prod.ext_iff] at ht
    refine ⟨?_, ht.2⟩
    rw [← ht.1, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
  have w113729 : Real.log E.P = (E.N₁ : ℝ) * E.m₁ * E.g.η := E.w484530.symm
  have hb : ∀ k, ∀ x ∈ F, (E.flat a₀ (S k) x.1 x.2 : ℝ) ≤
      S k (E.w196953 ^ q x * t.1) (u + q x * Real.log E.P) := by
    intro k x hx
    obtain ⟨h1, h2⟩ := key x hx
    have hm := w582901 (a₀ := a₀) (h.nonneg k) x.1 (w716291.w416854 E x.2)
    rw [w716291.w519549 E h.w643409] at hm
    convert hm using 2
    · exact h1.symm
    · rw [hu, w113729, ← h2]; push_cast; ring
  have inj : ∀ x ∈ F, ∀ y ∈ F, q x = q y → x = y := by
    intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := key x hx
    obtain ⟨hy1, hy2⟩ := key y hy
    refine Prod.ext ?_ ?_
    · rw [hx1, hy1, hxy]
    · rw [hxy] at hx2; omega
  have sub : F.image q ⊆ Finset.range (E.w646443 + 1) := by
    intro i hi
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _) |>.trans
      (Nat.sub_le _ _)))
  calc ∑ k, ∑ x ∈ F, (E.flat a₀ (S k) x.1 x.2 : ℝ)
      ≤ ∑ k, ∑ x ∈ F, S k (E.w196953 ^ q x * t.1) (u + q x * Real.log E.P) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun x hx => hb k x hx
    _ = ∑ x ∈ F, ∑ k, S k (E.w196953 ^ q x * t.1) (u + q x * Real.log E.P) := Finset.sum_comm
    _ = ∑ i ∈ F.image q, ∑ k, S k (E.w196953 ^ i * t.1) (u + i * Real.log E.P) :=
        (Finset.sum_image (f := fun i : ℕ => ∑ k, S k (E.w196953 ^ i * t.1) (u + i * Real.log E.P)) inj).symm
    _ ≤ ∑ i ∈ Finset.range (E.w646443 + 1), ∑ k, S k (E.w196953 ^ i * t.1) (u + i * Real.log E.P) :=
        Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ => Finset.sum_nonneg fun k _ => h.nonneg _ _ _
    _ ≤ M := hM t.1 u

theorem w812916 (h : w727536 E a₀ S n J) (m : ℕ) :
    ∑ k, w060503 m (w342988 a₀ (S k)) (E.v500975 (E.flat a₀ (S k))) ≤
      Fintype.card (L ≃ₐ[ℚ] L) * n * (E.w646443 * E.g.η + J * (E.w348346 + 2 * E.g.η)) :=
  w716291.w736066 E h.w643409 h.nonneg h.nat h.sum_le h.supp h.w162415 m

theorem w698569 (h : w727536 E a₀ S n J) (Z U : ℝ) :
    a₀ * w793670 E.P E.w196953 Z U (∑ k, S k) -
        8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * E.w368455 (E.w646443 - E.m₁) / E.P *
          ((J + 1) * E.w348346 + 1 / ((E.N₁ : ℝ) - 1)) ≤
      E.v167553 (fun τ j => ∑ k, E.flat a₀ (S k) τ j) := by
  classical
  choose s hs w718680 using h.w162415
  have w990265 : (∑ k, S k) = fun τ u => ∑ k, S k τ u := by
    funext τ u
    simp only [Finset.sum_apply]
  rw [w990265]
  refine w716291.w147386 E h.w643409 (s := s) (fun σ u => Finset.sum_nonneg fun k _ => h.nonneg k σ u)
    (fun σ u => h.sum_le σ u) ?_ hs ?_ ?_ Z U
  · intro σ u w713276
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero w713276
    exact h.supp k σ u hk
  · intro σ u u' w573381
    exact Finset.sum_congr rfl fun k _ => w718680 σ k u u' w573381
  · intro σ j _ w573381 μ hμ
    have hconst : ∀ k, ∀ μ' ∈ E.w317654 j, S k σ (Real.log (a₀ / μ')) = S k σ (Real.log (a₀ / μ)) :=
      fun k => w716291.w355212 E h.w643409 (w718680 σ k) w573381 hμ
    show ∑ k, S k σ (Real.log (a₀ / μ)) = ((∑ k, E.flat a₀ (S k) σ j : ℕ) : ℝ)
    push_cast
    exact Finset.sum_congr rfl fun k _ => (w330948 (h.nat k) hμ (hconst k)).symm

end Block

end w541013

end w920300

import P.M89925
import P.M28137
import P.M44118
import P.M19582
import P.M14500

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

section chain
variable {ι κ φ : Type} {n s k : ℕ}

theorem w238566 (p : ℕ) [Fact p.Prime] (r : w300491 p κ (v129527 (w080701.w702044 p) fun _ : ι => n))
    (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → v129527 (w080701.w702044 p) fun _ : ι => n) (j : ℕ) :
    null p (w080701.w702044 p) n k r τ γ U (j + 1) =
        null p (w080701.w702044 p) n k r τ γ U j ⊔ w707803 p n k r τ γ U j :=
  rfl

theorem w265788 (p : ℕ) [Fact p.Prime] (r : w300491 p κ (v129527 (w080701.w702044 p) fun _ : ι => n))
    (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → v129527 (w080701.w702044 p) fun _ : ι => n) (w : w300491 p ι (w080701.w702044 p)) :
    ∀ (j : ℕ) (F : v129527 (w080701.w702044 p) fun _ : ι => n), F ∈ null p (w080701.w702044 p) n k r τ γ U j →
      ev (w080701.w702044 p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ w707803 p n k r τ γ U i, ev (w080701.w702044 p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, w713276 => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (w713276 (by rw [h0, map_zero])).elim
  | j + 1, F, hF, w713276 => by
    rw [w238566] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases w055743 : ev (w080701.w702044 p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (w080701.w702044 p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact w713276 (by rw [map_add, h, w055743, add_zero])
      obtain ⟨i, hi, G, hG, w736210⟩ := w265788 p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, w736210⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, w055743⟩

end chain

section constants
private theorem w273044 (k s j : ℕ) : 0 ≤ w591178 k s j := by
  unfold w591178 w443216 w164545
  split_ifs
  · exact le_rfl
  · positivity

theorem w502218 (k : ℕ) : 0 ≤ w164545 k := by
  unfold w164545; positivity

theorem w285062 {k s : ℕ} (hθ : 0 < w864701 k s) (j : ℕ) : w864701 k s ≤ w762717 k s j := by
  unfold w762717
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)

theorem w047804 (k s j : ℕ) : w864701 k s ≤ w197929 k s j := by
  unfold w197929
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => w273044 k s i))
  unfold w443216; positivity

theorem w021271 {k s i j : ℕ} (hij : i ≤ j) : w769371 k s i ≤ w769371 k s j := by
  unfold w769371
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (w273044 k s 1) (w502218 k))
  refine pow_le_pow_right₀ ?_ (by omega)
  have : 0 ≤ (k : ℝ) ^ 2 / (3 * w164545 k) :=
      div_nonneg (sq_nonneg _) (by have := w502218 k; positivity)
  linarith

end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem w123221 (hs : 0 < s) : w591434 (ι := ι) (φ := φ) κ (⟨s - 1, by omega⟩ : Fin s) =
    Finset.univ := by
  ext l
  simp only [w591434, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases l with m | c | w825404 | w874362 | u
  · trivial
  · trivial
  · trivial
  · exact Fin.le_iff_val_le_val.2 (by have := w874362.1.isLt; simp only; omega)
  · trivial

theorem w978341 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : n ≤ k) (hs : s ≤ k) : Fintype.card (v973332 (w198376 ι κ φ n s)) ≤
        (4 * k ^ 2 + 2 * k + 1) * k := by
  have e : v973332 (w198376 ι κ φ n s) ≃ Σ l, Fin (w198376 ι κ φ n s l) :=
    { toFun := fun v => ⟨v.1.1, ⟨v.1.2, v.2⟩⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => Fintype.card_fin _)) ?_
  simp only [Fintype.sum_sum_type, w198376, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul, Fintype.card_unit, mul_one, Fintype.card_sum]
  have h1 := Nat.mul_le_mul hι hn
  have h2 := Nat.mul_le_mul hκ hn
  have h3 := Nat.mul_le_mul hs hφ
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul hs hι) hn
  have h5 : k * k ≤ k * k * k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ h
  nlinarith

theorem w291665 {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) {N : ℝ}
    (hN : 0 < N) : 0 < Module.finrank (w080701.w702044 p) (w461399 p dep (w080701.w702044 p) N) := by
  rw [Subspace.dual_finrank_eq]
  have h1 : (1 : v129527 (w080701.w702044 p) dep) ∈ w722469 p dep (w080701.w702044 p) N := by
    rw [w516864]
    intro a ha
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simpa [v957260] using hN
  exact Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨1, h1⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩

theorem w938735 {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type}
    [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : v129527 K dep}
    (hR : R ∈ w240864 p dep K 1 (θ * N)) :
    R ∈ w271546 p dep K (w502878 T) (μ * N) ∧ R ∈ w271546 p dep K 1 (μ * N) := by
  have w993775 : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [w606670]
    intro a ha
    have h1 : v957260 p (w502878 T) a ≤ v957260 p 1 a :=
      w946431 (fun l => by unfold w502878; split_ifs <;> simp) a
    linarith [(w516864.1 hR) a ha]
  · rw [w606670]
    intro a ha
    linarith [(w516864.1 hR) a ha]
end count

end w439130.w949381

import P.M65210
import P.M28137
import P.M44118
import P.M19582
import P.M14500

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w895625
open w439130 w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

variable [v074912]

section chain
variable {ι κ φ : Type} {n s k : ℕ}

private theorem w238566 (p : ℕ) [Fact p.Prime] (r : w300491 p κ (v129527 (w080701.w702044 p) fun _ : ι =>
    n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → v129527 (w080701.w702044 p) fun _ : ι => n) (j : ℕ) :
    null p (w080701.w702044 p) n k r τ γ U (j + 1) = null p
        (w080701.w702044 p) n k r τ γ U j ⊔ v823908.w658734 p n k r τ γ U j :=
  rfl

theorem w265788 (p : ℕ) [Fact p.Prime] (r : w300491 p κ (v129527 (w080701.w702044 p) fun _ : ι =>
    n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → v129527 (w080701.w702044 p) fun _ : ι => n) (w : w300491 p ι (w080701.w702044 p)) :
    ∀ (j : ℕ) (F : v129527 (w080701.w702044 p) fun _ : ι => n), F ∈ null p (w080701.w702044 p) n k r τ γ U j →
      ev (w080701.w702044 p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ v823908.w658734 p n k r τ γ U i, ev (w080701.w702044 p) (fun _ : ι => n) w G ≠ 0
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

theorem w500816 (p : ℕ) [Fact p.Prime] (y : v823908.w988133 ι κ φ s → ℤ) (z : ι → ℤ)
    (h : ∀ m, y (.inl m) ≡ z m [ZMOD (p : ℤ) ^ n]) (F : v129527 (w080701.w702044 p) fun _ : ι => n) :
    ev (w080701.w702044 p) (v823908.w651953 ι κ φ n s) (w664217 p (w080701.w702044 p) y)
        (v823908.w928214 (κ := κ) (φ := φ) (s :=
        s) p n F) =
      ev (w080701.w702044 p) (fun _ : ι => n) (w664217 p (w080701.w702044 p) z) F := by
  unfold v823908.w928214 ev
  rw [MvPolynomial.aeval_rename]
  congr 1
  congr 1
  funext v
  have ht := w049429 (p := p) (S := w080701.w702044 p) (ι := Unit) (z := fun _ => y (.inl v.1.1))
    (z' := fun _ => z v.1.1) (l := ()) (n := n) (h v.1.1)
  exact w711854.w763967.1 ht v.1.2 v.2

end chain

section constants
private theorem w273044 (k s j : ℕ) : 0 ≤ v823908.w749975 k s j := by
  unfold v823908.w749975 v823908.w871036 v823908.w929299
  split_ifs
  · exact le_rfl
  · positivity

theorem w285062 {k s : ℕ} (hθ : 0 < v823908.w004386 k s) (j : ℕ) : v823908.w004386 k s ≤
    v823908.w936705 k s j := by
  unfold v823908.w936705
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)

theorem w047804 (k s j : ℕ) : v823908.w004386 k s ≤ v823908.w273444 k s j := by
  unfold v823908.w273444
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => w273044 k s i))
  unfold v823908.w871036; positivity

end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem w938735 {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type}
    [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : v129527 K dep} (hR : R ∈ w240864 p dep K 1
        (θ * N)) :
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

end w403962.w895625

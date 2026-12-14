import P.M87160
import P.M28137
import Q.M77866
import P.M19792
import P.M04901

section

noncomputable section
namespace w403962.v823908
open w357961 w357961.w560388.w846893 MvPolynomial

section Index
variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

private theorem w308194 {T T' : Finset ι} (h : T ⊆ T') (l : ι) : w502878 T l ≤ w502878 T' l := by
  unfold w502878
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [DecidableEq ι] in
private theorem w483673 {dep : ι → ℕ} {y : w300491 p ι K} {ω ω' : ι → ℝ}
    (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} : w084218 dep K y ω θ ≤ w084218 dep K y ω' θ :=
  fun _ hQ => w230301.2 fun a ha => (w230301.1 hQ a ha).trans_le (w946431 h a)

end Index

theorem w265110 : w420976 := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [w958461 fun l hl => w049429 (h l ?_)]
  · exact w483673 (w308194 hT)
  · by_contra h'
    exact hl (by simp [w502878, h'])

section Span
open w548559
open scoped Polynomial

private theorem w154901 (l M : ℕ) {σ α k : Type} [Field k] [Infinite k]
    {w rk : σ → ℕ} {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]} (hT : w633124 w rk T)
    (P : MvPolynomial σ k) (N s : ℕ) (hP : P ≠ 0) (hl : P ∈ supported k {v | rk v < l})
    (hN : w821299 w N P) (hs : 0 < s) (hM : N ≤ M * s) :
    ∃ H : MvPolynomial σ k, H ≠ 0 ∧ w821299 w (w439130.w949381.w714063 l M) H ∧
      ∀ τ, w279396 rk τ → w469112 T τ → w423888 w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M P N s with
  | zero =>
    refine ⟨1, one_ne_zero, show w821299 w 0 1 by simpa using w821299.C (w := w) 0 (1 : k), ?_⟩
    intro τ _ _ h
    rw [show ({v | rk v < 0} : Set σ) = ∅ by simp, supported_empty, Algebra.mem_bot] at hl
    obtain ⟨c, rfl⟩ := hl
    rw [AlgHom.commutes] at h
    have hc : c ≠ 0 := by rintro rfl; simp at hP
    have := h 0 (by simp [mem_support_iff, hc])
    simp at this
    omega
  | succ l ih =>
    obtain ⟨H, U, P₁, r, hH, w169195, w654338, w959747, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [w654338, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; exact hP (by simpa using w654338)
    have hN₁ := hN.v873494 hP hd
    have hl₁ := w023605 hl hP hd
    obtain ⟨Q, hPQ, w314142, hQl, hQ⟩ := w613539 (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) :=
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, w428503, w266954, hs'', w384687, w536646⟩ :=
      elim hT.w030100 hT.w165958 hP₁ hPQ hl₁ hQl hN₁ w314142 (by omega) hM'
    obtain ⟨H', w837062, w362968, w841145⟩ := ih _ R N' s' hR w428503 w266954 hs'' w384687
    refine ⟨H * H', mul_ne_zero hH w837062, w169195.mul w362968, fun τ ht hc h => ?_⟩
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := w959747
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [w654338, map_mul] at h
      have h₁ := h.v058612 hU
      rw [w841145 τ ht hc (w536646 τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]

end Span

private theorem w611123 (d n M p : ℕ) [Fact p.Prime] (hp : w439130.w949381.w424983 d n M < p)
    (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : v129527 K fun _ : Fin d => n)
    (hθ : 0 < θ) (hN : N ≤ M * θ) (hQ : Q ∈ w271546 p _ K 1 N)
    (hω : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ w439130.w949381.w424983 d n M) →
      Q ∈ w084218 _ K (w664217 p K ω) 1 θ) : Q = 0 := by
  by_contra w307765
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have w679712 : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    calc N * ((p : ℝ) ^ n / p) ≤ M * (θ * ((p : ℝ) ^ n / p)) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hN hq
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (Nat.cast_nonneg M)
  obtain ⟨H, hH, w169195, w076112⟩ := w154901 (n * d) M (w548559.w330366 (p := p) (n := d)
    (k := K)) (rename w600693.w161593 Q) _ _
    (fun h => w307765 (rename_injective w600693.w161593 w600693.w404180 (by simpa using h)))
    (w600693.w894215 Q) (w600693.w544138 hQ) (Nat.succ_pos _) w679712
  obtain ⟨H₀, rfl, w795580⟩ := w548559.w683905.w890324 hp w169195
  refine hH ?_
  rw [w600693.w611123 hp w795580 fun ω h => ?_, map_zero]
  have h2 := w076112 (w548559.trans (w664217 p K ω)) (w548559.w965998 _) (w548559.w986792 _) (by
    rw [w600693.w050642]
    exact w600693.w757073 hθ (hω ω h))
  rw [w548559.w976085, w548559.ev, aeval_rename] at h2
  simpa [Function.comp_def, w657135, aeval_eq_eval] using h2

theorem w607789 : w600693 := by
  intro d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn w943557 hθ hN hQ hω z
  refine w162881.2 fun I hI => ?_
  have w795580 : D p K I Q ∈ w271546 p dep K 1 N := w606670.2 fun a ha =>
    (w606670.1 (w780248 I hQ) a ha).trans (sub_le_self _ (w073840 (fun _ => zero_le_one) I))
  have hind (ω : Fin d → ℤ) (h : ∀ i, 0 ≤ ω i ∧ ω i ≤ w439130.w949381.w424983 d n M) :
      D p K I Q ∈ w084218 dep K (w664217 p K fun l => eval ω (Ξ l)) 1 θ := w230301.2 fun a ha => by
    have h1 := w230301.1 (w080979 I (hω ω h)) a ha
    have h2 : v957260 p (w502878 T) a ≤ v957260 p 1 a :=
      w946431 (fun l => by unfold w502878; split_ifs <;> simp) a
    linarith
  have h0 := w611123 d n M p hp K _ θ _ hθ hN (w600693.w288347 hn w943557 w795580)
    fun ω h => w600693.w314584 hn ω (hind ω h)
  rw [← w600693.w079847 hn z, h0, map_zero]

end w403962.v823908

import P.M08708

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero w439130.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

private theorem w143537 (M : v827334 K δ Λ) (hδ : 1 ≤ δ) (l : List (ℕ × ℕ))
    (hl : ∀ p ∈ l, p.1 ≤ δ ∧ p.2 ≤ 2 * δ ^ 4) (A : (𝓞 K)[X][X]) (k n : ℕ)
    (hk : k + l.length ≤ 2 * δ ^ 5) (hn : n + 6 * δ ^ 3 * l.length ≤ 14 * δ ^ 8)
    (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    (w147541 M l A k).natDegree ≤ n + 6 * δ ^ 3 * l.length ∧
      (∀ j, ((w147541 M l A k).coeff j).natDegree ≤ n + 6 * δ ^ 3 * l.length) ∧
      w154556 (w147541 M l A k) ≤ Real.exp (3 * Λ + 100 * δ) ^ l.length * w154556 A := by
  induction l generalizing A k n with
  | nil => simpa [w147541] using ⟨hA, hA'⟩
  | cons p l ih =>
    have hp := hl p (by simp)
    have hl' : ∀ q ∈ l, q.1 ≤ δ ∧ q.2 ≤ 2 * δ ^ 4 := fun q hq => hl q (by simp [hq])
    simp only [List.length_cons] at hk hn ⊢
    have w424931 : w147541 M (p :: l) A k = w147541 M l (w192772 M p.1 p.2 k A) (k + 1) := rfl
    obtain ⟨hd, hd'⟩ := w234003 M p.1 p.2 k n A hA hA'
    have hh := w187742 M hδ p.1 p.2 k n hp.1 hp.2 (by omega) (by nlinarith) A hA hA'
    obtain ⟨h1, h2, h3⟩ := ih hl' (w192772 M p.1 p.2 k A) (k + 1) (n + 6 * δ ^ 3) (by omega)
        (by nlinarith) hd hd'
    rw [w424931]
    refine ⟨by nlinarith, fun j => by nlinarith [h2 j], ?_⟩
    calc w154556 (w147541 M l (w192772 M p.1 p.2 k A) (k + 1))
        ≤ Real.exp (3 * Λ + 100 * δ) ^ l.length * w154556 (w192772 M p.1 p.2 k A) := h3
      _ ≤ Real.exp (3 * Λ + 100 * δ) ^ l.length * (Real.exp (3 * Λ + 100 * δ) * w154556 A) :=
          mul_le_mul_of_nonneg_left hh (by positivity)
      _ = Real.exp (3 * Λ + 100 * δ) ^ (l.length + 1) * w154556 A := by ring

theorem w747452 (M : v827334 K δ Λ) (hδ : 1 ≤ δ) (A : (𝓞 K)[X][X]) (hA : A.natDegree ≤ 2 * δ ^ 3)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ 2 * δ ^ 3) :
    (w668750 M δ (2 * δ ^ 4) A).natDegree ≤ 14 * δ ^ 8 ∧
      (∀ j, ((w668750 M δ (2 * δ ^ 4) A).coeff j).natDegree ≤ 14 * δ ^ 8) ∧
      w154556 (w668750 M δ (2 * δ ^ 4) A) ≤ Real.exp
          ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) * w154556 A := by
  set l := (List.range δ).flatMap fun e => (List.range (2 * δ ^ 4)).map fun i =>
      (e + 1, 2 * δ ^ 4 - i) with hl
  have hlen : l.length = 2 * δ ^ 5 := by
    simp [hl, List.length_flatMap, List.sum_replicate]
    ring
  have hmem : ∀ p ∈ l, p.1 ≤ δ ∧ p.2 ≤ 2 * δ ^ 4 := by
    intro p hp
    simp only [hl, List.mem_flatMap, List.mem_range, List.mem_map] at hp
    obtain ⟨e, he, i, -, rfl⟩ := hp
    exact ⟨by simp; omega, by simp⟩
  have w446747 : 2 * δ ^ 3 + 6 * δ ^ 3 * (2 * δ ^ 5) ≤ 14 * δ ^ 8 := by
    have : δ ^ 3 ≤ δ ^ 8 := Nat.pow_le_pow_right hδ (by norm_num)
    nlinarith
  obtain ⟨h1, h2, h3⟩ := w143537 M hδ l hmem A 0 (2 * δ ^ 3) (by omega)
      (by rw [hlen]; exact w446747) hA hA'
  rw [hlen] at h1 h2 h3
  refine ⟨h1.trans w446747, fun j => (h2 j).trans w446747, ?_⟩
  change w154556 (w147541 M l A 0) ≤ _
  rw [← Real.exp_nat_mul] at h3
  convert h3 using 3
  push_cast
  ring

end w403962.w578840

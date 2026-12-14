module
public import P.M58536
import P.M58801
import P.M08473

@[expose] public section

namespace w439130.v447140
open w357961.w560388.w846893 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem w744804 (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    w199037 p dep K (X l) = X (w846084.v906890 h0 l) ^ p ^ (dep l - 1) := by
  rw [w199037, aeval_X, ← w846084.w995281 (p := p) (w846084.v906890 h0 l)]
  rfl

omit [DecidableEq ι] in
private theorem w595817 (h1 : ∀ l, dep l = 1) {Q : v129527 K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ w548977 p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ w199037 p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := w846084.w767608 (w744804 (p := p) h0) (R := Q) fun b _ =>
    w846084.w538312 (fun l l' hl => congrArg (fun w : v973332 dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have w713276 : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have w795580 : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← w846084.w465123 (p := p) h0]
    exact w423200.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 w713276
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, w713276, fun b hb => ?_, w795580 a ha, hh⟩
  exact_mod_cast (w795580 b (mem_support_iff.2 hb)).trans (w795580 a ha).symm

private theorem w638294 [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : v129527 K dep} {γ : ℝ}
    {N₁ : ℕ} (hQ : Q ≠ 0) (hγ : Q ∈ w548977 p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : v129527 K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ w548977 p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ w401531 p dep _ K Q' ∈ w652669 p 2 Q := by
  let y : v973332 dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, w437305, hle₁, w731726, hs₁⟩ := w542307 hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := w631856 hy hy0 hQ₁ w437305 hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := w846084.w555270 hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact w067411 w731726 hD'

private theorem w880056 (S N : ℕ) : N ≤ w858573 S N :=
  (Nat.le_succ N).trans (Nat.le_self_pow (by positivity) _)

private theorem w385201 (S N : ℕ) : w858573 S ((N + 1) * N) ≤ w858573 (S + 1) N := by
  unfold w858573
  rw [pow_succ', pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  rw [sq, mul_add_one]
  exact Nat.add_le_add_left (Nat.le_add_left 1 N) _

theorem w517179 : w496835 := by
  intro S
  induction S with
  | zero =>
    intro N₁ p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, w646079, rfl⟩ := w595817 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, (Nat.cast_le.1 (w646079.trans_le hN)).trans (w880056 _ _),
      w846084.w772659 (by positivity) _⟩
  | succ S ih =>
    intro N₁ p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, w646079, rfl⟩ := w595817 h1 hQ hγ
      exact ⟨h, δ, hh, hδ, (Nat.cast_le.1 (w646079.trans_le hN)).trans (w880056 _ _),
        w846084.w772659 (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have w667311 : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ :=
      w638294 w667311 hQ hγ hN ((w880056 _ _).trans_lt hp)
    obtain ⟨hle, w918091, hS'⟩ := w846084.w456006 h0 w667311 hS
    obtain ⟨h, δ, hh, hδ, w407098, hb⟩ :=
      ih ((N₁ + 1) * N₁) p ((w385201 S N₁).trans_lt hp) K ι _ Q' γ' w918091 hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, w407098.trans (w385201 S N₁), ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← w856641 hle w918091 h, h2]
    exact w067411 hD (w930522 hle hb)

end w439130.v447140

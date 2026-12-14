import P.M98974
import P.M11137

noncomputable section
namespace w439130.E.v692232.w727035
open MvPolynomial w357961.w560388.w846893 w439130.E.v692232

section w427422
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem w810456 (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    w199037 p dep K (X l) = X (w846084.v906890 h0 l) ^ p ^ (dep l - 1) := by
  rw [w199037, aeval_X, ← w846084.w995281 (p := p) (w846084.v906890 h0 l)]
  rfl

omit [DecidableEq ι] in
private theorem w708363 (h1 : ∀ l, dep l = 1) {Q : v129527 K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ w548977 p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ w199037 p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := w846084.w767608 (w810456 (p := p) h0) (R := Q) fun b _ =>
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

private theorem w985290 [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : v129527 K dep} {γ : ℝ} {N₁ : ℕ}
    (hQ : Q ≠ 0) (hγ : Q ∈ w548977 p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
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

end w427422

theorem w966926 : w815987 := by
  unfold w815987
  intro S
  induction S with
  | zero =>
    intro N₁
    show w727626 0 N₁ N₁
    intro p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, w646079, rfl⟩ := w708363 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (w646079.trans_le hN), w846084.w772659 (by positivity) _⟩
  | succ S ih =>
    intro N₁
    rw [w868232]
    have hκ := ih (w269027 N₁)
    intro p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, w646079, rfl⟩ := w708363 h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (w646079.trans_le hN)), w846084.w772659 (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have w667311 : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := w985290 w667311 hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, w918091, hS'⟩ := w846084.w456006 h0 w667311 hS
    obtain ⟨h, δ, hh, hδ, w407098, hb⟩ := hκ p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' w918091 hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right w407098, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← w856641 hle w918091 h, h2]
    exact w067411 hD (w930522 hle hb)

theorem w465465 : w219327 := by
  intro s m l κ hm hκ p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := w165295 hP hP0
  have w054075 : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := w606670.1 (w440543 h1) a ha
    rw [w423200.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, w767044, hh, hδ, hI⟩ := hκ p hp K (Fin 2) (w158898 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ w054075
  refine ⟨h, δ, w767044, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (w202732 hγ (w952297 (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := w307208 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end w439130.E.v692232.w727035

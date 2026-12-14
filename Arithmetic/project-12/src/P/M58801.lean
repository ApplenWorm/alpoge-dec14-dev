module
public import P.M28689
import P.M08473
import P.M82888

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep w103486 : ι → ℕ} {K : Type} [Field K]

variable (p K dep w103486) in
def w401531 : v129527 K w103486 →ₐ[K] v129527 K dep := ev K w103486 (w300491.v254319 (fun l => dep l - w103486 l) (w317477 p dep K))

variable (p K dep) in
def w199037 : MvPolynomial ι K →ₐ[K] v129527 K dep := aeval fun l => (w317477 p dep K l).coeff 0 ^ p ^ (dep l - 1)

theorem w911167 {c : ℝ} {Q R : v129527 K dep} (h : R ∈ w652669 p c Q) (I : v174850 dep) : D p K I R ∈ w652669 p (c + v957260 p 1 I) Q :=
  w846084.w850731 h I

theorem w067411 {c c' : ℝ} {Q R : v129527 K dep} (h : R ∈ w652669 p c Q) : w652669 p c' R ≤ w652669 p (c + c') Q := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨I, hI, rfl⟩
  exact w846084.w531450 (by linarith) Q (w911167 h I)

omit [Fintype ι] [DecidableEq ι] in
private theorem w979181 [CharP K p] (h : ∀ l, w103486 l ≤ dep l) (v : v973332 w103486) :
    w401531 p dep w103486 K (X v) = X (w846084.v926054 h v) ^ p ^ (dep v.1.1 - w103486 v.1.1) := by
  rw [w401531, w695311, w300491.v254319, WittVector.iterate_frobenius_coeff, ← w846084.w995281 (p := p) (w846084.v926054 h v)]
  rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem w810456 (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    w199037 p dep K (X l) = X (w846084.v906890 h0 l) ^ p ^ (dep l - 1) := by
  rw [w199037, aeval_X, ← w846084.w995281 (p := p) (w846084.v906890 h0 l)]
  rfl

theorem w930522 [CharP K p] (h : ∀ l, w103486 l ≤ dep l) {c : ℝ} {Q R : v129527 K w103486} (hR : R ∈ w652669 p c Q) :
    w401531 p dep w103486 K R ∈ w652669 p c (w401531 p dep w103486 K Q) :=
  w846084.w921002 (w979181 h) hR

theorem w856641 [CharP K p] (h : ∀ l, w103486 l ≤ dep l) (h0 : ∀ l, 1 ≤ w103486 l) (f : MvPolynomial ι K) :
    w401531 p dep w103486 K (w199037 p w103486 K f) = w199037 p dep K f := by
  have : (w401531 p dep w103486 K).comp (w199037 p w103486 K) = w199037 p dep K := by
    refine algHom_ext fun l => ?_
    have he : dep l - w103486 l + (w103486 l - 1) = dep l - 1 := by
      have := h l
      have := h0 l
      omega
    rw [AlgHom.comp_apply, w810456 h0, map_pow, w979181 h, w810456 fun l => (h0 l).trans (h l), ← pow_mul, ← pow_add]
    exact congrArg (fun k => X _ ^ p ^ k) he
  exact DFunLike.congr_fun this f

theorem w952297 (h0 : ∀ l, 1 ≤ dep l) {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    w199037 p dep K f ∈ w548977 p dep K 1 δ := by
  refine w423200.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := w846084.w182281 (w810456 h0) hb
  rw [w846084.w465123 h0]
  exact congrArg Nat.cast (hf (mem_support_iff.1 ha))

theorem w631856 [CharP K p] [Infinite K] {y : v973332 dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : v129527 K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ w548977 p dep K 1 γ) (hs : Q ∈ supported K {u : v973332 dep | u ≠ y}) :
    ∃ (Q' : v129527 K (Function.update dep y.1.1 y.1.2)) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ w548977 p _ K 1 γ' ∧ γ' ≤ γ ∧
      w401531 p dep _ K Q' ∈ w652669 p 1 Q := by
  obtain ⟨R, γ', hR, w775405, hγ', w582426, hRs, w221876⟩ := w846084.w612176 hy hQ hγ hs
  have hle : ∀ l, Function.update dep y.1.1 y.1.2 l ≤ dep l := fun l => by
    by_cases hl : l = y.1.1
    · rw [hl, Function.update_self]; omega
    · rw [Function.update_of_ne hl]
  obtain ⟨Q', hQ', hQR⟩ := w846084.w303945 (w979181 hle) w775405
    (fun b hb w hw => by
      have w503105 := w.2
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self] at hw
        rw [hl] at w503105
        obtain rfl : w = y := Subtype.ext (Prod.ext hl (by omega))
        exact w846084.w247745.1 hRs b hb
      · rw [Function.update_of_ne hl] at hw
        omega)
    (fun b hb w => by
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self, ← hy, Nat.add_sub_cancel_left, pow_one]
        exact w846084.w885402 (w221876 w hl) hb
      · rw [Function.update_of_ne hl, Nat.sub_self, pow_zero]
        exact one_dvd _)
  refine ⟨Q', γ', ?_, hQ', hγ', hQR ▸ w582426⟩
  rintro rfl
  exact hR (by rw [← hQR, map_zero])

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

theorem w245915 (S N₁ : ℕ) : ∃ κ : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : v129527 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ w548977 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ w199037 p dep K h ∈ w652669 p (2 * S) Q := by
  induction S generalizing N₁ with
  | zero =>
    refine ⟨N₁, fun p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, w646079, rfl⟩ := w708363 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (w646079.trans_le hN), w846084.w772659 (by positivity) _⟩
  | succ S ih =>
    obtain ⟨κ, hκ⟩ := ih ((N₁ + 1) * N₁)
    refine ⟨max N₁ κ, fun p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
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

theorem w202732 {c γ δ : ℝ} {Q R : v129527 K dep} (hQ : Q ∈ w548977 p dep K 1 γ) (hR : R ∈ w548977 p dep K 1 δ)
    (h : R ∈ w652669 p c Q) :
    R ∈ Submodule.span K {x | ∃ I : v174850 dep, v957260 p 1 I ≤ c ∧ ∃ A ∈ w271546 p dep K 1 δ, x = D p K I Q * A} := by
  have hc := w846084.w495690 (δ := δ) hQ h 1
  rwa [mul_one, w846084.w813507 hR] at hc

end w357961.w560388.w846893

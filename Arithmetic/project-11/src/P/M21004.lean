module

public import P.M61141
public import P.M17604
import P.M09361
import P.M61806

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def w548497 [Val] (D j : ℕ) (p : w049791) (l s : ℕ) : Prop := ∃ A : w383603 (w689164 l), w375796 D j p A ∧
  ∀ row st side, w101355 s (A row st side) ∧ ∀ a, w988864 j (j + 1) (A row st side a) ∧ w225675 D (A row st side a) ≤ 2 ^ (2 * s)
def w634755 [Val] (D j : ℕ) (p : w049791) (l s : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    (fl : G → Equiv.Perm H) (β ld : ℕ) : Prop := ∀ q : H, ∃ A : w767177 (w689164 l) H G β ld, w754777 D j p fl (· + q) A ∧
  ∀ st v, w101355 s (A st v) ∧ ∀ a, w988864 j (j + 1) (A st v a) ∧ w225675 D (A st v a) ≤ 2 ^ (2 * s)

theorem w008368 [Val] {D j l s : ℕ} {p : w049791} (h : w483981 D j p 4 (2 ^ l) s) :
    w548497 D j p l (1000 * (s + 2 ^ l)) := w190664 h

def w429216 {k d : ℕ} (g : Fin d → v188849 k) (β ld K C C' b n : ℕ) (φ : (Fin (K * n) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧ ∀ (V : Val) (D j l : ℕ), V.v753664 j φ → (C + C' + b) * n ≤ D →
    n ∣ 2 ^ l → K * n ≤ 2 ^ l → w634755 D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * w553964 (2 ^ l)⟩ l
      (K * 2 ^ l * w553964 (2 ^ l)) (fun i => Equiv.addRight (g i)) β ld

theorem w748540 (h : w159696) : ∃ K₀ : ℕ, ∀ ν k₀ : ℕ, ∃ k ≥ k₀, ∃ (d : ℕ) (g : Fin d → v188849 k) (β ld : ℕ),
    0 < d ∧ d ^ ν ≤ 2 ^ k ∧ 0 < β ∧ (ld + 1) * d ≤ K₀ * β ∧ ∃ n₀ b K : ℕ, 0 < K ∧ ∀ C C' n : ℕ, 1 ≤ C →
      K * (C + b) ≤ C' → n₀ * (C + C') ^ 3 ≤ n → ∃ φ, w429216 g β ld K C C' b n φ := by
  obtain ⟨K₀, h⟩ := h
  refine ⟨K₀ + 1, fun ν k₀ => ?_⟩
  obtain ⟨k, hk, d, g, β, ld, hd, hν, hβ, hg, w760782, n₀, b, h⟩ := h ν k₀
  obtain ⟨n₁, h₁⟩ := w047098.w990658 b
  have hK : 0 < w047098.w067778 (2 ^ k) d β ld := by unfold w047098.w067778; omega
  refine ⟨k, hk, d, g, β, ld, hd, hν, by omega, by rw [add_mul, add_mul]; omega,
    n₀ + n₁ + 2 * w047098.w067778 (2 ^ k) d β ld, b, _, hK, fun C C' n hC hC' hn => ?_⟩
  have h1 : 1 ≤ C' := (Nat.mul_pos hK (by omega)).trans_le hC'
  have h2 : ∀ a ≤ n₀ + n₁ + 2 * w047098.w067778 (2 ^ k) d β ld, a * (C + C') ^ 3 ≤ n := fun a ha =>
    (Nat.mul_le_mul_right _ ha).trans hn
  obtain ⟨φ, h3, h4⟩ := w047098.w339272 hd (by omega) hg (h C C' n hC h1 (h2 _ (by omega))) le_rfl hC hC'
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans (h2 _ (by omega))) (h₁ _ n (by omega) (h2 _ (by omega)))
  exact ⟨φ, h3, h4⟩

lemma w548497.mono [Val] {D j l s s' : ℕ} {p p' : w049791} (h : w548497 D j p l s) (h0 : s ≤ s') (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : w548497 D j p' l s' := by
  obtain ⟨A, ⟨ψ, w881442, hψ⟩, hA⟩ := h
  exact ⟨A, ⟨ψ, fun x => (w881442 x).mono h1 h2 h3 h4, hψ⟩, fun row st side => ⟨w550935 (hA row st side).1 h0, fun a =>
    ⟨((hA row st side).2 a).1, ((hA row st side).2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩⟩
lemma w634755.mono [Val] {D j l s s' β ld : ℕ} {p p' : w049791} {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {fl : G → Equiv.Perm H} (h : w634755 D j p l s fl β ld) (h0 : s ≤ s') (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : w634755 D j p' l s' fl β ld := fun q => by
  obtain ⟨A, w881442, hA⟩ := h q
  exact ⟨A, fun x => (w881442 x).mono h1 h2 h3 h4, fun st v => ⟨w550935 (hA st v).1 h0, fun a =>
    ⟨((hA st v).2 a).1, ((hA st v).2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩⟩

end
end w357961.v810778.v900361

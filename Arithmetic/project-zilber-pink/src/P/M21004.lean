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
    w548497 D j p l (1000 * (s + 2 ^ l)) := by
  obtain ⟨A, hA, hW⟩ := w190664 h
  exact ⟨A, hA, hW⟩

def w429216 {k d : ℕ} (g : Fin d → v188849 k) (β ld K C C' b n : ℕ) (φ : (Fin (K * n) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧ ∀ (V : Val) (D j l : ℕ), V.v753664 j φ → (C + C' + b) * n ≤ D →
    n ∣ 2 ^ l → K * n ≤ 2 ^ l → w634755 D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * w553964 (2 ^ l)⟩ l
      (K * 2 ^ l * w553964 (2 ^ l)) (fun i => Equiv.addRight (g i)) β ld

theorem w748540 (h : w159696) : ∃ K₀ : ℕ, ∀ ν k₀ : ℕ, ∃ k ≥ k₀, ∃ (d : ℕ) (g : Fin d → v188849 k) (β ld : ℕ),
    0 < d ∧ d ^ ν ≤ 2 ^ k ∧ 0 < β ∧ (ld + 1) * d ≤ K₀ * β ∧ ∃ n₀ b K : ℕ, 0 < K ∧ ∀ C C' n : ℕ, 1 ≤ C →
      K * (C + b) ≤ C' → n₀ * (C + C') ^ 3 ≤ n → ∃ φ, w429216 g β ld K C C' b n φ := by
  obtain ⟨w943703, hR⟩ := h
  refine ⟨w943703 + 1, fun ν k₀ => ?_⟩
  obtain ⟨k, hk, d, g, β, ld, hd, w687296, w787461, hg, w760782, n₀, b, hN⟩ := hR ν k₀
  obtain ⟨n₁, hn₁⟩ := w047098.w990658 b
  have hβ : 0 < β := lt_of_lt_of_le hd w787461
  set K := w047098.w067778 (2 ^ k) d β ld with w423438
  have hK0 : 0 < K := by simp only [w423438, w047098.w067778]; omega
  refine ⟨k, hk, d, g, β, ld, hd, w687296, hβ, by nlinarith, n₀ + n₁ + 2 * K, b, K, hK0, fun C C' n hC hC' hn => ?_⟩
  have hS : 1 ≤ (C + C') ^ 3 := Nat.one_le_pow _ _ (by omega)
  have w320015 : 1 ≤ C' := le_trans (by nlinarith) hC'
  have e := Nat.mul_le_mul_left (n₀ + n₁ + 2 * K) hS
  obtain ⟨φ, hφ, hA⟩ := w047098.w339272 (J := (C + C' + b) * n) hd hβ hg
    (hN C C' n hC w320015 (by nlinarith) ) le_rfl hC hC' (by nlinarith) (hn₁ (C + C') n (by omega) (by nlinarith))
  exact ⟨φ, hφ, fun V D j l hV hD hm hl q => hA V D j l hV hD hm hl q⟩

lemma w548497.mono [Val] {D j l s s' : ℕ} {p p' : w049791} (h : w548497 D j p l s) (h0 : s ≤ s') (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : w548497 D j p' l s' := by
  obtain ⟨A, ⟨ψ, hψ, hA⟩, hW⟩ := h
  refine ⟨A, ⟨ψ, fun x => (hψ x).mono h1 h2 h3 h4, hA⟩, fun row st side => ⟨w550935 (hW row st side).1 h0, fun a => ?_⟩⟩
  obtain ⟨he, hn⟩ := (hW row st side).2 a
  exact ⟨he, hn.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
lemma w634755.mono [Val] {D j l s s' β ld : ℕ} {p p' : w049791} {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {fl : G → Equiv.Perm H} (h : w634755 D j p l s fl β ld) (h0 : s ≤ s') (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : w634755 D j p' l s' fl β ld := by
  intro q
  obtain ⟨A, hA, hW⟩ := h q
  refine ⟨A, fun x => (hA x).mono h1 h2 h3 h4, fun st v => ⟨w550935 (hW st v).1 h0, fun a => ?_⟩⟩
  obtain ⟨he, hn⟩ := (hW st v).2 a
  exact ⟨he, hn.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩

end
end w357961.v810778.v900361

module

public import P.M07105
import P.M80834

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

abbrev w557457 (D w886607 : Type) :=
  Σ q : w050441 D w886607 ⊕ w161820 D w886607, Fin (q.elim (fun _ => 640) fun _ => 1279)

open w357961.v810778.v900361.v895175 in
theorem star (D w886607 : Type) [Fintype D] [Fintype w886607] (c : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c', ∀ (𝒜 : w892357) (X : Type) [Fintype X] (π : D → Equiv.Perm X) nR N K (B : ℕ) (Ψ : ℝ),
    𝒜.v364617 → 𝒜.k < 𝒜.km →
    w679305 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) →
    w645653 𝒜 c nR N (fun (k : D × w084172 D w886607 × w084172 D w886607) b o => (w855738 π k.1 b o, cond b k.2.2 k.2.1)) K Ψ →
    c' * (K + 1) < 𝒜.z → card X * card (D × w084172 D w886607 × w084172 D w886607) * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb →
    c' * card X * 𝒜.Γ.v115716 c' ≤ 𝒜.nb →
    w645653 (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X))
      (fun (k : w557457 D w886607) b => w356495 π k.1 b)
      (c' * (K + 1)) ((1 + δ) * (Ψ / 640) + c' * card X + c' * (𝒜.z * 𝒜.σ₁)) := by
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = card (w161820 D w886607) * (14 * c + 1400 + 2) + (14 * c + 1400) := ⟨_, rfl⟩
  obtain ⟨ε, hε0, w243958⟩ : ∃ ε : ℝ, 0 < ε ∧ (1 + ε) ^ 2 = 1 + δ :=
    ⟨√(1 + δ) - 1, by simpa using Real.sqrt_lt_sqrt zero_le_one (by linarith : 1 < 1 + δ),
      by simpa using Real.sq_sqrt (by linarith : 0 ≤ 1 + δ)⟩
  obtain ⟨t, ht⟩ := exists_nat_ge (1 + δ + 2 * (1 + ε) * (1 + ε⁻¹))
  obtain ⟨c₂, hc₂⟩ := norm (w050441 D w886607 ⊕ w161820 D w886607) (Fin 5) v490912 (by rintro (_ | _) <;> simp)
    (card (w050441 D w886607) * (c₁ + 2) + card (w084172 D w886607 × w084172 D w886607) + card (w161820 D w886607 × Fin 4) + 22 * c₁ + 7000)
    hε0
  obtain ⟨c', hc'⟩ : ∃ c', c' = 2 * c₂ + 40 + t * card (w161820 D w886607) + 4 * card (w161820 D w886607) + t +
    card (w084172 D w886607) + c := ⟨_, rfl⟩
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ ok hk hX w790653 hz hB hnR hnb => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, w501155, V, hR, hV, hS, hO, hK, hΨ⟩ := w790653
  obtain ⟨A, ⟨ψ, hψ, w920820⟩, hA⟩ := hX
  have h2K : 2 * (K + 1) ≤ c' * (K + 1) := Nat.mul_le_mul_right _ (by omega)
  have w845572 : K < 𝒜.z := by omega
  have hzs : 𝒜.z ≤ 𝒜.Γ.v115716 c' := (Nat.le_self_pow (by omega) _).trans w016631
  obtain ⟨V', hV', hS'⟩ := v891008 ok hk hψ hV (fun _ _ _ => (hK ..).trans w845572.le)
    (hR.trans hnR)
    (le_trans (by
      rw [Fintype.card_prod, mul_comm (card X)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (w881320 (by omega))) hnb)
    (le_trans (by
      rw [Fintype.card_prod _ (Fin _), Fintype.card_prod (w161820 D w886607) X, Fintype.card_fin]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hzs) hnb) hS
  set bit := fun u b => (.inr (u, b) : R ⊕ ((w161820 D w886607 × X) × Fin 𝒜.z) × (Bool ⊕ Unit))
  set n' := fun k o (ω : R ⊕ ((w161820 D w886607 × X) × Fin 𝒜.z) × (Bool ⊕ Unit) → F) =>
    n k o fun r => ω (.inl r)
  have w143865 : ∀ k o, w300739 𝒜.Γ c (n' k o) := fun k o => (hO k o).comp Sum.inl
  have hμ : ∀ o, w300739 𝒜.Γ c₁ (v665522 n' bit o) := fun o => by rw [hc₁]; exact w500362 bit o w143865
  have ho : ∀ o, w300739 𝒜.Γ c₁ fun ω => opt (v665522 n' bit o ω) := fun o => (hμ o).map opt
  have w379275 : ∀ k o ω, n' k o ω ≤ K := fun _ _ _ => hK ..
  have hr : ∀ ω o g row, (v665522 n' bit o ω g).2 row ≤ 8 * w910061 (v665522 n' bit o ω g).1 := fun ω o g _ =>
    w833488 ((Nat.div_le_self _ _).trans ((min_le_left _ _).trans ((w379275 _ o ω).trans w845572.le)))
  have w367556 : c₂ * (2 * K + 1) ≤ c' * (K + 1) := by
    nlinarith [Nat.mul_le_mul_right (K + 1) (show 2 * c₂ ≤ c' by omega)]
  have w962639 := w393974 (𝒜 := 𝒜.next 1) ho (by intros; rfl) (v629579 hA w920820 hμ w379275
    (by show 2 * K ≤ 𝒜.z; omega) (fun ω h => v596482 (hΨ _ (w997852 h)) hB) hS')
  refine (hc₂ (𝒜.next 1) X X _ _ (w356495 π · ·)
    (fun q p o ω => w236842 π cl (n' · · ω) (v665522 n' bit · ω) (fun o => opt (v665522 n' bit o ω)) q p o)
    (2 * K) _ (3 * B) _ _ _ hV' (fun _ _ => Equiv.injective _)
    (fun q p o => (w418340 (fun _ _ => (w143865 ..).mono (by omega)) hμ ho q p o).mono (by omega))
    (w962639.mono (by omega) le_rfl) (fun q p o ω => w118237 (by intros; rfl) (hr ω) (w379275 · · ω) q p o)
    (w367556.trans_lt hz)
    (fun ω h => (w876668 (by intros; rfl) (hr ω)).trans
      (Nat.mul_le_mul_left 3 (v596482 (hΨ _ (w997852 h)) hB)))
    (fun ω h => w674304 (bit := bit) hε0 (fun k o => (w379275 k o ω).trans w845572.le)
      (w343827 h) (hΨ _ (w997852 h)))).mono (by omega) ?_ ?_ w367556 ?_
  · rw [Fintype.card_sum (α := R), Fintype.card_prod _ (Bool ⊕ Unit), Fintype.card_prod _ (Fin _),
      Fintype.card_prod (w161820 D w886607) X, Fintype.card_fin, Fintype.card_sum, Fintype.card_bool,
      Fintype.card_unit]
    nlinarith [Nat.mul_le_mul_right (card X * 𝒜.z) (show 3 * card (w161820 D w886607) ≤ c' by omega)]
  · nlinarith [Nat.mul_le_mul_right B (show 31 ≤ c' by omega),
      Nat.mul_le_mul_right (card X) (show 4 * card (w161820 D w886607) ≤ c' by omega)]
  · have hw : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁ := by positivity
    nlinarith [congrArg (· * (Ψ / 640 + card (w161820 D w886607) * card X)) w243958,
      mul_le_mul_of_nonneg_right
        (show 1 + δ ≤ t by linarith [show 0 ≤ 2 * (1 + ε) * (1 + ε⁻¹) by positivity])
        (by positivity : (0 : ℝ) ≤ card (w161820 D w886607) * card X),
      mul_le_mul_of_nonneg_right (show 2 * (1 + ε) * (1 + ε⁻¹) ≤ t by linarith) hw,
      mul_le_mul_of_nonneg_right (show (c₂ : ℝ) + t * card (w161820 D w886607) ≤ c' by
        exact_mod_cast (by omega : c₂ + t * card (w161820 D w886607) ≤ c')) (Nat.cast_nonneg (card X)),
      mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ c' by exact_mod_cast (by omega : t ≤ c')) hw]
end
end w357961.v810778.v900361

module
public import P.M93831
public import P.M99911
public import P.M77551
public import P.M52893
public import P.M84256
public import P.M85243
public import P.M26956
public import P.M94676
public import P.M38826
public import P.M11275
public import P.M79683

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

namespace w636875

section Helpers

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' w856897 : σ → ℕ)
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (w856897 α)]

theorem w489019 : v527728 (v482624 N ch q q' w856897) := by
  intro c
  let e : {p : v476208 N ch q w856897 × w441683 N ch q q' // v482624 N ch q q' w856897 p = c} ≃
      (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (w856897 k.1.1)) ×
        (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q' k.1.1)) :=
    { toFun := fun p => (fun k => (p.1.1 k).2, p.1.2.1)
      invFun := fun ex => ⟨(fun k => (c k.1 - (((ex.1 k).val : ℕ) : ZMod (q k.1.1)) -
          ((w856897 k.1.1 * (ex.2 k).val : ℕ) : ZMod (q k.1.1)), ex.1 k), ex.2, fun k => c k.1), by
        funext k
        by_cases h : k.1 ∈ ch
        · simp only [v482624, dif_pos h]
          abel
        · simp only [v482624, dif_neg h]⟩
      left_inv := by
        rintro ⟨⟨C, X', Z⟩, rfl⟩
        refine Subtype.ext (Prod.ext (funext fun k => Prod.ext ?_ rfl) (Prod.ext rfl (funext fun k => ?_)))
        · simp only [v482624, dif_pos k.2]
          abel
        · simp only [v482624, dif_neg k.2]
      right_inv := fun ex => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.piEquivPiSubtypeProd (fun k : σ × Fin N => k.1 ∈ ch) fun k => ZMod (q k.1))]
  simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card]
  rw [Finset.prod_mul_distrib]
  ring

theorem w979539 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] : v527728 (Prod.fst : Γ × Δ → Γ) := by
  intro c
  let e : {p : Γ × Δ // p.1 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨(c, d), rfl⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, rfl⟩
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem w135047 {σ : Type} [DecidableEq σ] {m : ℕ} (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ)
    (ch : Finset σ) (hA : ∀ j, A j ⊆ ch) (d L : σ → ℝ) (hd : ∀ α, 0 ≤ d α)
    (hL : ∀ α ∈ ch, L α ≤ Real.log (w484347 Q A α)) :
    ∑ α ∈ ch, d α * L α ≤ ∑ j, Real.log (Q j) * ∑ α ∈ A j, d α := by
  have hsplit : ∀ α, Real.log (w484347 Q A α) =
      ∑ j ∈ Finset.univ.filter (fun j => α ∈ A j), Real.log (Q j) := by
    intro α
    unfold w484347
    rw [Nat.cast_prod, Real.log_prod]
    intro j _
    exact_mod_cast (Q j).2.ne_zero
  calc ∑ α ∈ ch, d α * L α ≤ ∑ α ∈ ch, d α * Real.log (w484347 Q A α) :=
        Finset.sum_le_sum fun α hα => mul_le_mul_of_nonneg_left (hL α hα) (hd α)
    _ = ∑ α ∈ ch, ∑ j ∈ Finset.univ.filter (fun j => α ∈ A j), d α * Real.log (Q j) := by
        simp only [hsplit, Finset.mul_sum]
    _ = ∑ j, ∑ α ∈ A j, d α * Real.log (Q j) := by
        rw [Finset.sum_comm' (t' := Finset.univ) (s' := A)]
        intro α j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact ⟨fun h => h.2, fun h => ⟨hA j h, h⟩⟩
    _ = ∑ j, Real.log (Q j) * ∑ α ∈ A j, d α := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => mul_comm _ _

end Helpers

end w636875

section w673210

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' w856897 : σ → ℕ)

abbrev w546849 : Type := ∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q k.1.1) × ZMod (w856897 k.1.1)

abbrev w121170 : Type :=
  (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q' k.1.1)) × (∀ k : {k : σ × Fin N // k.1 ∉ ch}, ZMod (q k.1.1))

def w162626 (p : w546849 N ch q w856897 × w121170 N ch q q') : ∀ k : σ × Fin N, ZMod (q k.1) := fun k =>
  if h : k.1 ∈ ch then
    (p.1 ⟨k, h⟩).1 + (((p.1 ⟨k, h⟩).2.val : ℕ) : ZMod (q k.1)) + ((w856897 k.1 * (p.2.1 ⟨k, h⟩).val : ℕ) : ZMod (q k.1))
  else p.2.2 ⟨k, h⟩

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (w856897 α)]

theorem w649529 (Z : w131897 → w546849 N ch q w856897 × w121170 N ch q q') (w512847 : w369767 Z) :
    w369767 fun o => w162626 N ch q q' w856897 (Z o) :=
  w369767.comp w512847 (w636875.w489019 N ch q q' w856897)

theorem w612913 (Z : w131897 → w546849 N ch q w856897 × w121170 N ch q q') (w512847 : w369767 Z) :
    w369767 fun o => (Z o).1 :=
  w369767.comp w512847 w636875.w979539

def w303964 {w : w178017} (y : w889322 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) : w889322 w (w121170 N ch q q') :=
  w889322.proj (w889322.w883630 (y.v663963 (w162626 N ch q q' w856897) (w649529 N ch q q' w856897))
    ((w889322.w780036 (Γ := w546849 N ch q w856897) ρ).v663963 Prod.fst (w612913 N ch q q' w856897)))

end w673210

theorem w787682 (hH : w416668) : ∃ c : ℕ, ∀ (w : w178017), w595660 w.A →
    ∀ (sc : w816080) (g : w566519) (S z : ℝ), w698470 c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.w514595 sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.w514595 sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → w551197 w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : w131897 → ZMod (q' α)), w369767 X →
        |w225675 ((ζ' α h).Y X) ^ 2 - w081091 sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (y : w889322 w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : w131897 → ∀ k : σ × Fin N, ZMod (q k.1), w369767 X → w.v090508 (y.Y X) R D o ∧
        dist (y.Y X) (w.w300709 N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∃ (w856897 : σ → ℕ) (_ : ∀ α, NeZero (w856897 α)),
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (w856897 α) P) ∧
      (∀ α ∈ ch, (w856897 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) ∧
      (∀ α ∈ ch, Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T) ≤ Real.log (w856897 α)) ∧
      ∀ Z : w131897 → w121170 N ch q q', w369767 Z →
        dist ((w303964 N ch q q' w856897 y (S ^ 10).toNNReal).Y Z)
            ((w889322.box (w889322.v361912 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).tow889322)
              (w889322.v361912 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).tow889322)).Y Z) ≤
          (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) ∧
        w.v090508 ((w303964 N ch q q' w856897 y (S ^ 10).toNNReal).Y Z)
          (2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T)
          (D - N * ∑ α ∈ ch, w942090 sc.n (a α) *
              (Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) +
            ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z))
          (o + 2 / sc.T) := by
  obtain ⟨w593578, hP⟩ := w574359 hH
  obtain ⟨w151872, hI⟩ := w636875.w064994 hH
  obtain ⟨cH, w757326⟩ := w636875.w278196 hH
  obtain ⟨c, w860387, w906234, w702812, hc1⟩ : ∃ c : ℕ, w593578 ≤ c ∧ w151872 ≤ c ∧ cH ≤ c ∧ 1 ≤ c :=
    ⟨max (max w593578 w151872) (max cH 1), by omega, by omega, by omega, by omega⟩
  refine ⟨c, ?_⟩
  intro w hw sc g S z w160648 σ _ _ N a q Ω _ w617340 J M hM w199363 w951312 ch q' _ w566095 w402867 ζ' hζ' y R D o ε hy hR1 hRT
    hD0 w509188 w116903 w122121 hε0 w316566
  obtain ⟨m, Q, A, hm, w743560, w869645, w723079, hA, hb, w728137⟩ :=
    hP c w860387 w hw sc g S z w160648 σ N a q Ω w617340 J ch q' (fun α => NeZero.one_le) w402867
  have w157426 : ∀ j, A j ⊆ ch := fun j => by rw [hA j]; exact Finset.filter_subset _ _
  let w856897 : σ → ℕ := fun α => if α ∈ ch then w484347 Q A α else 1
  have w507582 : ∀ α, w856897 α ≠ 0 := by
    intro α
    by_cases h : α ∈ ch
    · simp only [w856897, if_pos h, w484347]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => (Q j).2.ne_zero
    · simp only [w856897, if_neg h]
      exact one_ne_zero
  haveI w079911 : ∀ α, NeZero (w856897 α) := fun α => ⟨w507582 α⟩
  have w706512 : ∀ α ∈ ch, w856897 α = w484347 Q A α := fun α h => if_pos h
  have w352372 : sc.T < sc.lo := by
    obtain ⟨_, _, _, w874779, w691213, _⟩ := w160648.w654594
    have hT := sc.w487912
    have hc0 : c ≠ 0 := by omega
    have h1 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) hc0
    have hβ : sc.T ≤ g.β := h1.trans w874779
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ (by nlinarith) hc0
    nlinarith
  have hcop : ∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (w856897 α) P := by
    intro α hα P hP'
    rw [w706512 α hα]
    unfold w484347
    apply Nat.Coprime.prod_left
    intro j _
    rw [Nat.coprime_primes (Q j).2 P.2]
    intro w214820
    have h1 : ((Q j : ℕ) : ℝ) ≤ sc.T := (w869645 j).2
    have h2 : sc.lo ≤ ((P : ℕ) : ℝ) := (sc.w694196 P hP').1
    have h3 : ((Q j : ℕ) : ℝ) = ((P : ℕ) : ℝ) := by exact_mod_cast w214820
    linarith
  have hb1 : ∀ α ∈ ch, (w856897 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α := fun α h => by
    rw [w706512 α h]; exact (w728137 α h).1
  refine ⟨w856897, w079911, hcop, hb1, fun α h => by rw [w706512 α h]; exact (w728137 α h).2, fun Z w512847 => ?_⟩
  obtain ⟨C, hC, w180535⟩ := w264918 (w636875.v476208 N ch q w856897) w512847.1
  have w858106 : w369767 (v908891 C Z) := w250976.mpr ⟨hC, w512847, w180535⟩
  have w203956 : (w303964 N ch q q' w856897 y (S ^ 10).toNNReal).Y Z =
      w831599 Z (w636875.pre N ch q q' w856897 y (S ^ 10).toNNReal C Z) := by
    rw [w303964, w889322.w636330 _ C Z w858106]
    rfl
  rw [w203956]
  refine ⟨hI c w906234 w hw sc g S z w160648 σ N a q Ω w617340 J M hM w199363 w951312 ch q' w566095 w402867 ζ' hζ' y R D o ε hy hR1
    hRT hD0 w509188 w116903 w122121 hε0 w316566 w856897 hcop hb1 C Z w858106, ?_⟩
  refine w178017.v090508.mono _ (w757326 c w702812 w hw sc g S z w160648 σ N a q Ω w617340 J M hM w199363 w951312 ch q' w566095 w402867 ζ' hζ' y R D o ε hy hR1
    hRT hD0 w509188 w116903 w122121 hε0 w316566 m Q A hm w743560 w869645 w723079 w157426 hb w856897 w706512 hcop hb1 C Z w858106) le_rfl ?_ le_rfl
  have w110546 : ∀ α, 0 ≤ w942090 sc.n (a α) := fun α =>
    Finset.sum_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => NNReal.coe_nonneg _
  have hL := w636875.w135047 Q A ch w157426 (fun α => w942090 sc.n (a α))
    (fun α => Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) w110546
    (fun α h => (w728137 α h).2)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have := mul_le_mul_of_nonneg_left hL hN
  linarith

end w920300

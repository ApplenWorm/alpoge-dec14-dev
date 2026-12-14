module
public import P.M77306
public import P.M43750
public import P.M00621
public import P.M95840
public import P.M26784
public import P.M43688

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.w865716
open w357961 w357961.w080701 w903466 w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable (w : w883580.Field.v690086.w178017 L) {sc : w816080} (G : w865716 (w.v072991 1) w.w809109) {G₀ e₀ ε₀ : ℝ}
  (a : ℕ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)

def w984260 (w473444 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.w223076 sc.ω τ' (G.M k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  w381257 Finset.univ fun τ' => (w473444 G.n 0 τ').Y fun o => w909024 (w.v072991 1) (G.M 0) (G.w641148 0 o)

def w649167 (w473444 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.w223076 sc.ω τ' (G.M k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  w381257 ((Finset.range G.n \ {0}) ×ˢ Finset.univ) fun w212697 =>
    (w473444 (G.n - w212697.1) w212697.1 w212697.2).Y fun o => w909024 (w.v072991 1) (G.M w212697.1) (G.w641148 w212697.1 o)

theorem w984036 {g : w566519} {p₀ : v921748 L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ} (C : v887503 g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ}
    (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (w143865 : 0 < G.n)
    (w473444 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.w223076 sc.ω τ' (G.M k) sc.n (C.S r τ').w321324 G₀ G₀ e₀ sc.τ ε₀) :
    dist (G.w148614 w (fun r τ' => (C.S r τ').w321324) w473444)
      (G.w984260 w (fun r τ' => (C.S r τ').w321324) w473444 ⊞₂ G.w649167 w (fun r τ' => (C.S r τ').w321324) w473444) ≤
      20 * sc.e := by
  classical
  have hω : w.w231743 sc.ω := hF.w654594.2.2.1.2.1
  have w110546 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.v304463
  have w579870 : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by linarith
  have w916902 : (1 : ℝ) ≤ w.w809109 := w110546.trans w.w284840
  have hc : w.w809109 ≤ sc.T := by
    have w754179 : w.w809109 ^ 10 ≤ sc.T := hF.w654594.2.2.2
    have : w.w809109 ≤ w.w809109 ^ 10 := le_self_pow₀ w916902 (by norm_num)
    linarith
  have w779677 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.v462080, ← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  have w621942 : sc.T + 1 ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
  let w048350 : ∀ k, w131897 → w778835 w.D (G.M k) := fun k o => w909024 (w.v072991 1) (G.M k) (G.w641148 k o)
  have w051239 : ∀ k, k ≤ G.n → w369767 (w048350 k) := fun k hk => G.w792467 hk
  have hε₀ : 0 ≤ ε₀ := le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P)
    ((w473444 (G.n - 0) 0 1).names (w048350 0) (w051239 0 (Nat.zero_le _)))
  let a : Fin G.n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i => (C.S (G.n - i.1) i.2).w321324
  let V : Fin G.n → w131897 → 𝓞 L := fun α => G.w641148 α
  let e : ℕ × (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) :=
    fun w212697 => (if h : w212697.1 < G.n then ⟨w212697.1, h⟩ else ⟨0, w143865⟩, w212697.2)
  have he : ∀ (k : ℕ) (hk : k < G.n) (τ' : L ≃ₐ[ℚ] L), e (k, τ') = (⟨k, hk⟩, τ') := by
    intro k hk τ'
    simp only [e, dif_pos hk]
  let J : ∀ i : ℕ × (L ≃ₐ[ℚ] L), w.w223076 sc.ω (e i).2 (G.M i.1) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀ :=
    fun i => w473444 (G.n - ((e i).1 : ℕ)) i.1 i.2
  have ha : ∀ α, w849085 sc.n (a α) := fun α => C.w018420 _ _
  have hN1 : 1 ≤ (G.n + 1) * Fintype.card w.D := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) w.v598649.ne')
  have w130203 := hF.card_le
  have h1 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by
    push_cast; linarith [hF.share]
  have h3 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ≤ Real.exp sc.T := by
    push_cast; linarith [w130203, w621942, w579870]
  have hJ2 : ∀ (k : ℕ) (hk : k < G.n) (τ' : L ≃ₐ[ℚ] L),
      (J (k, τ')).Y (w048350 k) = (w473444 (G.n - k) k τ').Y (w048350 k) := by
    intro k hk τ'
    show (w473444 (G.n - ((e (k, τ')).1 : ℕ)) k τ').Y (w048350 k) = _
    rw [he k hk τ']
  have h2 : 60 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * e₀ ≤ sc.e := by
    push_cast; linarith [hF.w880505]
  have h4 : 50 * w.w809109 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by
    push_cast; linarith [hF.w137594]
  have w932147 : w.w937997 sc a V (G.w148614 w (fun r τ' => (C.S r τ').w321324) w473444) := by
    let s : Finset (ℕ × (L ≃ₐ[ℚ] L)) := Finset.range G.n ×ˢ Finset.univ
    have hmem : ∀ i ∈ s, i.1 < G.n := fun i hi => Finset.mem_range.1 (Finset.mem_product.1 hi).1
    have w167635 : (w381257 s fun i => (J i).Y (w048350 i.1)) = G.w148614 w (fun r τ' => (C.S r τ').w321324) w473444 := by
      refine w660159 fun i hi => ?_
      obtain ⟨k, τ'⟩ := i
      exact hJ2 k (hmem _ hi) τ'
    have hinj : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := by
      rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
      rw [he k (hmem _ hi), he l (hmem _ hj)] at hij
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
      rw [hij.1, hij.2]
    have ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0 := by
      rintro ⟨k, τ'⟩ hα
      refine absurd ?_ (hα ((k : ℕ), τ') (Finset.mem_product.2 ⟨Finset.mem_range.2 k.2, Finset.mem_univ _⟩))
      rw [he k k.2]
    have hcard : s.card ≤ (G.n + 1) * Fintype.card w.D := by
      rw [Finset.card_product, Finset.card_range, Finset.card_univ, w779677]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hZ' : ∀ i ∈ s, w369767 (w048350 i.1) := fun i hi => w051239 i.1 (hmem i hi).le
    have hV' : ∀ i ∈ s, V (e i).1 = w.w623945 1 (w048350 i.1) := by
      rintro ⟨k, τ'⟩ hi
      rw [he k (hmem _ hi)]
      exact (G.w058114 (hmem _ hi).le).symm
    have key := w.w789799 (sc := sc) (q := fun i => G.M i.1) s hcard hN1 e hinj a ha0 ha J
      hω hε₀ (fun i => w048350 i.1) hZ' V hV' hF.w694187 h1 h2 hF.w001496 hF.w198360 h3 h4
    rw [w167635] at key
    exact key
  have w707494 : w.w937997 sc a V
      (G.w984260 w (fun r τ' => (C.S r τ').w321324) w473444 ⊞₂ G.w649167 w (fun r τ' => (C.S r τ').w321324) w473444) := by
    let s₂ : Finset (ℕ × (L ≃ₐ[ℚ] L)) := (Finset.range G.n \ {0}) ×ˢ Finset.univ
    have w145499 : ∀ i ∈ s₂, i.1 < G.n ∧ i.1 ≠ 0 := by
      intro i hi
      have h := (Finset.mem_product.1 hi).1
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at h
      exact h
    let e₁ : (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) := fun τ' => (⟨0, w143865⟩, τ')
    let J₁ : ∀ τ' : L ≃ₐ[ℚ] L, w.w223076 sc.ω (e₁ τ').2 (G.M 0) sc.n (a (e₁ τ')) G₀ G₀ e₀ sc.τ ε₀ :=
      fun τ' => w473444 G.n 0 τ'
    have w153396 : (w381257 s₂ fun i => (J i).Y (w048350 i.1)) = G.w649167 w (fun r τ' => (C.S r τ').w321324) w473444 := by
      refine w660159 fun i hi => ?_
      obtain ⟨k, τ'⟩ := i
      exact hJ2 k (w145499 _ hi).1 τ'
    have w180136 : (w381257 Finset.univ fun τ' => (J₁ τ').Y (w048350 0)) = G.w984260 w (fun r τ' => (C.S r τ').w321324) w473444 :=
      rfl
    have he₁ : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), ∀ j ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
        e₁ i = e₁ j → i = j := by
      intro i _ j _ hij
      simp only [e₁, Prod.mk.injEq] at hij
      exact hij.2
    have he₂ : ∀ i ∈ s₂, ∀ j ∈ s₂, e i = e j → i = j := by
      rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
      rw [he k (w145499 _ hi).1, he l (w145499 _ hj).1] at hij
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
      rw [hij.1, hij.2]
    have w763903 : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), ∀ j ∈ s₂, e₁ i ≠ e j := by
      rintro τ' _ ⟨k, τ''⟩ hj hij
      rw [he k (w145499 _ hj).1] at hij
      simp only [e₁, Prod.mk.injEq, Fin.mk.injEq] at hij
      exact (w145499 _ hj).2 hij.1.symm
    have ha0 : ∀ α, (∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), e₁ i ≠ α) → (∀ j ∈ s₂, e j ≠ α) → a α = 0 := by
      rintro ⟨k, τ'⟩ h₁ h₂
      by_cases hk : (k : ℕ) = 0
      · refine absurd ?_ (h₁ τ' (Finset.mem_univ _))
        simp only [e₁, Prod.mk.injEq, and_true]
        exact Fin.ext hk.symm
      · refine absurd ?_ (h₂ ((k : ℕ), τ') (Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩))
        · rw [he k k.2]
        · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
          exact ⟨k.2, hk⟩
    have hcard : (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card + s₂.card ≤ (G.n + 1) * Fintype.card w.D := by
      have w344415 : s₂.card ≤ G.n * Fintype.card w.D := by
        rw [Finset.card_product, Finset.card_univ, w779677]
        refine Nat.mul_le_mul_right _ ?_
        exact (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_range _).le
      rw [Finset.card_univ, w779677]
      nlinarith
    have hV₁ : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), V (e₁ i).1 = w.w623945 1 (w048350 0) :=
      fun _ _ => (G.w058114 (Nat.zero_le _)).symm
    have hV₂ : ∀ i ∈ s₂, V (e i).1 = w.w623945 1 (w048350 i.1) := by
      rintro ⟨k, τ'⟩ hi
      rw [he k (w145499 _ hi).1]
      exact (G.w058114 (w145499 _ hi).1.le).symm
    have h2' : 3600 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * e₀ ≤ sc.e := by
      push_cast; linarith [hF.w372963]
    have w110434 : (50 * w.w809109 * ((((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G := by
      push_cast; linarith [hF.w241515]
    have key := w883580.Field.v690086.w580004.w783975 w (sc := sc) (q₁ := fun _ => G.M 0)
      (q₂ := fun i => G.M i.1) Finset.univ s₂ hcard hN1 e₁ e he₁ he₂ w763903 a ha0 ha J₁ J hω hε₀
      (fun _ => w048350 0) (fun _ _ => w051239 0 (Nat.zero_le _)) (fun i => w048350 i.1)
      (fun i hi => w051239 i.1 (w145499 i hi).1.le) V hV₁ hV₂ hF.w694187 h1 h2' hF.w001496 hF.w198360 h3 w110434
    rw [w180136, w153396] at key
    exact key
  refine w883580.Field.v690086.w178017.w937997.v591684 w w932147 w707494 hω hc (fun α => ?_)
    (w883580.Field.w865716.w873249.w148042 w G hF w143865)
  have h0 : v780494 (fun o => V α o ≠ V α o) = 0 := by
    exact w357961.w080701.v724198.w206529 fun o h => h rfl
  rw [h0]
  linarith [sc.w282656]

end w883580.Field.w865716

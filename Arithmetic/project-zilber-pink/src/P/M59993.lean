module
public import P.M64671
public import P.M34956
public import P.M87564
public import P.M08896
public import P.M09271
public import P.M72875

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w904492 w883580.Field

namespace w300283

theorem w913631 {ι : Type} [DecidableEq ι] {m : ℕ} (E : ι → w131897 → ZMod m) {i j i' j' : ι} (hi'i : i' ≠ i)
    (w574242 : i' ≠ j) (w200045 : j' ≠ i) (s χ : ZMod m) :
    w026286 (w026286 E i' j' χ) i j s = w026286 (w026286 E i j s) i' j' χ := by
  funext α ω
  by_cases hα : α = i
  · subst hα
    simp [w026286, Function.update_of_ne hi'i.symm, Function.update_of_ne w574242.symm, Function.update_of_ne hi'i]
  · by_cases hα' : α = i'
    · subst hα'
      simp [w026286, Function.update_of_ne hi'i, Function.update_of_ne w200045]
    · simp [w026286, Function.update_of_ne hα, Function.update_of_ne hα']

theorem w230828 (w : w883580.w178017) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {b : ι → ℕ → ℝ → ℝ≥0} (hb : ∀ i, w849085 n (b i)) {i j : ι} (hij : i ≠ j) (w917417 : b i = b j)
    (χ : ZMod ((P : ℕ) ^ n)) {F : ι → w131897 → ZMod ((P : ℕ) ^ n)} (hF : w369767 fun o α => F α o) :
    w.v896483 P n b (w026286 F i j χ) = w.v896483 P n b F := by
  have key := w883580.w178017.w682671 w P h7 hb hij 0 (fun m μ _ => by simp [w917417]) 1 χ hF
  convert key using 2
  funext α o
  by_cases h : α = i
  · subst h; simp [w026286]
  · simp [w026286, Function.update_of_ne h]

def w320320 {κ G : Type} [DecidableEq κ] [DecidableEq G] {m : ℕ} (E : Option κ × G → w131897 → ZMod m) (j : κ)
    (w501155 : G) (c : G → ZMod m) (S : Finset G) : Option κ × G → w131897 → ZMod m :=
  fun i o => if i.1 = none ∧ i.2 ∈ S ∧ i.2 ≠ w501155 then E i o + c i.2 * E (some j, i.2) o else E i o

variable {κ G : Type} [DecidableEq κ] [DecidableEq G] {m : ℕ}

theorem w452900 (E : Option κ × G → w131897 → ZMod m) (j : κ) (w501155 : G) (c : G → ZMod m) :
    w320320 E j w501155 c ∅ = E := by
  funext i o
  simp [w320320]

theorem w641373 (E : Option κ × G → w131897 → ZMod m) (j : κ) (w501155 : G) (c : G → ZMod m) (S : Finset G) :
    w320320 E j w501155 c (insert w501155 S) = w320320 E j w501155 c S := by
  funext i o
  simp only [w320320, Finset.mem_insert]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem w697056 (E : Option κ × G → w131897 → ZMod m) (j : κ) (w501155 : G) (c : G → ZMod m) {S : Finset G} {a : G}
    (ha : a ∉ S) (w789970 : a ≠ w501155) :
    w320320 E j w501155 c (insert a S) = w026286 (w320320 E j w501155 c S) (none, a) (some j, a) (c a) := by
  funext i o
  by_cases hi : i = (none, a)
  · subst hi
    simp [w026286, w320320, ha, w789970]
  · rw [w026286, Function.update_of_ne hi]
    obtain ⟨w674330, w399631⟩ := i
    simp only [ne_eq, Prod.mk.injEq, not_and] at hi
    simp only [w320320, Finset.mem_insert]
    split_ifs <;> first | rfl | (exfalso; tauto)

theorem w219265 (w : w883580.w178017) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} [Fintype κ] [Fintype G]
    (b : Option κ × G → ℕ → ℝ → ℝ≥0) (hb : ∀ i, w849085 n (b i)) (j : κ) (w501155 : G)
    (heq : ∀ τ', τ' ≠ w501155 → b (none, τ') = b (some j, τ')) (c : G → ZMod ((P : ℕ) ^ n))
    (E : Option κ × G → w131897 → ZMod ((P : ℕ) ^ n)) (hE : w369767 fun o i => E i o) (S : Finset G) :
    (w369767 fun o i => w320320 E j w501155 c S i o) ∧ w.v896483 P n b (w320320 E j w501155 c S) = w.v896483 P n b E ∧
      ∀ x, w.v896483 P n b (w026286 (w320320 E j w501155 c S) (none, w501155) (some j, w501155) x) =
        w.v896483 P n b (w026286 E (none, w501155) (some j, w501155) x) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have w833458 : ((none : Option κ), w501155) ≠ (some j, w501155) := by simp
  refine Finset.induction_on S ?_ ?_
  · rw [w452900]
    exact ⟨hE, rfl, fun _ => rfl⟩
  · intro a S ha ih
    by_cases w789970 : a = w501155
    · subst w789970
      rw [w641373]
      exact ih
    · rw [w697056 E j w501155 c ha w789970]
      obtain ⟨hU, hM, hL⟩ := ih
      have w713276 : ((none : Option κ), a) ≠ (some j, a) := by simp
      refine ⟨w883580.w259887 w713276 hU _, (w230828 w h7 hb w713276 (heq a w789970) _ hU).trans hM, fun x => ?_⟩
      rw [w913631 _ (i := (none, w501155)) (j := (some j, w501155)) (by simpa using w789970) (by simp) (by simp)]
      rw [w230828 w h7 hb w713276 (heq a w789970) _ (w883580.w259887 w833458 hU x)]
      exact hL x

end w300283

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w882915 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (w501155 : L ≃ₐ[ℚ] L)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (heq : ∀ τ', τ' ≠ w501155 → b (none, τ') = b (some (.inr j), τ')) (hb : ∀ i, w849085 n (b i)) (V : Option (σ₀ ⊕ σ₁) → w131897 → 𝓞 L)
    {τ τ' : ℝ} (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)) (hE : w.w356504 P n τ E V)
    (u : 𝓞 L) {Θ : Type} [Fintype Θ] (Z : w131897 → Θ) (w568087 : Θ → 𝓞 L)
    (w546330 : v780494 (fun o => w568087 (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ τ') (A₀ : Finset (σ₀ ⊕ σ₁))
    (κ : σ₀ ⊕ σ₁ → Θ → 𝓞 L) (hκ : ∀ γ ∈ A₀, ∀ o, V (some γ) o = κ γ (Z o)) :
    ∃ s : ℤ, (s : ZMod ((P : ℕ) ^ n)) = w.w293067 P n (w501155 • u) ∧
    ∃ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n), w369767 (fun o i => E' i o) ∧
      (∀ i, i.1 ≠ none ∨ i.2 = w501155 → E' i = E i) ∧
      w.v886128.v896483 P n b E' = w.v886128.v896483 P n b E ∧
      (∀ x : ZMod ((P : ℕ) ^ n), w.v886128.v896483 P n b (w026286 E' (none, w501155) (some (.inr j), w501155) x) =
        w.v886128.v896483 P n b (w026286 E (none, w501155) (some (.inr j), w501155) x)) ∧
      v780494 (fun o => w798301 E' (none, w501155) (some (.inr j), w501155) (some s) o ≠ w.w293067 P n (w501155 • w568087 (Z o))) ≤
        2 * τ + τ' ∧
      (∀ τ'', τ'' ≠ w501155 → v780494 (fun o => E' (none, τ'') o ≠ w.w293067 P n (τ'' • w568087 (Z o))) ≤ 2 * τ + τ') ∧
      ∀ γ ∈ A₀, ∀ τ'', v780494 (fun o => E' (some γ, τ'') o ≠ w.w293067 P n (τ'' • κ γ (Z o))) ≤ τ := by
  classical
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have w400209 : w369767 fun o (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => E i o := by
    have := hE.1
    convert this
  obtain ⟨hU, hM, hL⟩ := w300283.w219265 w.v886128 h7 b hb (.inr j) w501155 heq
    (fun τ'' => w.w293067 P n (τ'' • u)) E w400209 Finset.univ
  set E' := w300283.w320320 E (.inr j) w501155 (fun τ'' => w.w293067 P n (τ'' • u)) Finset.univ with w745764
  have w763468 : ∀ i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L), i.1 ≠ none ∨ i.2 = w501155 → E' i = E i := by
    intro i hi
    funext o
    rw [w745764, w300283.w320320, if_neg]
    rintro ⟨h1, -, h3⟩
    rcases hi with hi | hi
    · exact hi h1
    · exact h3 hi
  have w399197 : ∀ τ'', τ'' ≠ w501155 → ∀ o,
      E' (none, τ'') o = E (none, τ'') o + w.w293067 P n (τ'' • u) * E (some (.inr j), τ'') o := by
    intro τ'' hτ o
    simp [w745764, w300283.w320320, hτ]
  have key : ∀ τ'' o, E (none, τ'') o = w.w293067 P n (τ'' • V none o) →
      E (some (.inr j), τ'') o = w.w293067 P n (τ'' • V (some (.inr j)) o) →
      w568087 (Z o) = V none o + u * V (some (.inr j)) o →
      E (none, τ'') o + w.w293067 P n (τ'' • u) * E (some (.inr j), τ'') o = w.w293067 P n (τ'' • w568087 (Z o)) := by
    intro τ'' o h1 h2 h3
    rw [h1, h2, h3, smul_add, smul_mul', map_add, w.w305434 hP]
  have bound : ∀ τ'', v780494 (fun o => E (none, τ'') o + w.w293067 P n (τ'' • u) * E (some (.inr j), τ'') o ≠
      w.w293067 P n (τ'' • w568087 (Z o))) ≤ 2 * τ + τ' := by
    intro τ''
    calc _ ≤ τ + (τ + τ') := w357961.w080701.w181844.w268309 (hE.2 none τ'')
          (w357961.w080701.w181844.w278166 (hE.2 (some (.inr j)) τ'') w546330) (fun o h1 h23 => by
            simp only [not_not, not_or, ne_eq] at h1 h23 ⊢
            exact key τ'' o h1 h23.1 h23.2)
      _ = 2 * τ + τ' := by ring
  refine ⟨((w.w293067 P n (w501155 • u)).val : ℤ), by rw [Int.cast_natCast, ZMod.natCast_zmod_val], E', by convert hU, w763468, hM,
    hL, ?_, ?_, ?_⟩
  · have h0 : E' (none, w501155) = E (none, w501155) := w763468 _ (Or.inr rfl)
    have h1 : E' (some (.inr j), w501155) = E (some (.inr j), w501155) := w763468 _ (Or.inl (by simp))
    have hs : (((w.w293067 P n (w501155 • u)).val : ℤ) : ZMod ((P : ℕ) ^ n)) = w.w293067 P n (w501155 • u) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    simp only [w798301, Option.elim, h0, h1, hs]
    exact bound w501155
  · intro τ'' hτ
    simp only [w399197 τ'' hτ]
    exact bound τ''
  · intro γ hγ τ''
    rw [w763468 (some γ, τ'') (Or.inl (by simp))]
    simp only [← hκ γ hγ]
    exact hE.2 (some γ) τ''

end w883580.Field.v690086

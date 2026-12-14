module
public import P.M54430
import P.M88768
import P.M68406

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field
open w357961 w357961.w080701 w903466 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w357961.w560388.w911996 D)
  {n : ℕ} {T w139207 : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

namespace w599548

def v831783 {I : Type} [DecidableEq I] {i j : I} (hij : i ≠ j) :
    Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit) ≃ I where
  toFun
    | none => i
    | some (.inl x) => x.1
    | some (.inr _) => j
  invFun x := if h : x = i then none else if h' : x = j then some (.inr ()) else some (.inl ⟨x, h, h'⟩)
  left_inv := by
    rintro (_ | (⟨x, hx1, hx2⟩ | ⟨⟩))
    · simp
    · simp [hx1, hx2]
    · simp [Ne.symm hij]
  right_inv := by
    intro x
    by_cases h : x = i
    · subst h; simp
    · by_cases h' : x = j
      · subst h'; simp [h]
      · simp [h, h']

theorem w320273 {κ I Γ : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] [Fintype Γ] (f : κ ≃ I) {E : I → w131897 → Γ}
    (hE : w369767 fun ω α => E α ω) : w369767 fun ω α => E (f α) ω := by
  let g : (I → Γ) ≃ (κ → Γ) :=
    { toFun := fun h α => h (f α)
      invFun := fun h k => h (f.symm k)
      left_inv := fun h => by funext k; simp
      right_inv := fun h => by funext α; simp }
  exact w063112.w523873 hE g

theorem w566094 {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → w131897 → ZMod m) (i j : σ) (c : ZMod m)
    (k : σ) (ω : w131897) :
    w026286 E i j c k ω = Function.update (fun α => E α ω) i (E i ω + c * E j ω) k := by
  by_cases h : k = i
  · subst h; simp [w026286]
  · simp [w026286, Function.update_of_ne h]

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w357961.w560388.w911996 D)
  {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) {i j : I}

theorem w623754 (hij : i ≠ j) (hb : ∀ α, w849085 n (b α)) (E : I → w131897 → ZMod (p ^ n))
    (hE : w369767 fun ω α => E α ω) :
    w839212 S n (fun α => b (v831783 hij α)) (fun α => E (v831783 hij α)) none (some (.inr ())) =
      w839212 S n b E i j := by
  funext s
  unfold w839212
  have hU : w369767 fun ω k => w026286 E i j (s : ZMod (p ^ n)) k ω := by
    have h := w357961.w080701.w695525.w571633 hE hij 1 (s : ZMod (p ^ n))
    convert h using 2 with ω
    funext α
    rw [w566094]
    by_cases h' : α = i
    · subst h'; simp
    · simp [Function.update_of_ne h']
  rw [← Cone.w186621 S (v831783 hij) hb hU]
  congr 1
  funext ω α
  rw [w566094, w566094]
  rcases α with _ | (⟨x, hx1, hx2⟩ | ⟨⟩)
  · simp [v831783]
  · simp [v831783, hx1]
  · simp [v831783, Ne.symm hij]

theorem w775102 (hij : i ≠ j) (α : Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit)) :
    v831783 hij (Equiv.swap none (some (.inr ())) α) = Equiv.swap i j (v831783 hij α) := by
  rcases α with _ | (⟨x, hx1, hx2⟩ | ⟨⟩)
  · simp [v831783]
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    exact (Equiv.swap_apply_of_ne_of_ne hx1 hx2).symm
  · simp [v831783]

theorem w315629 {w139207 : ℝ} {k : ℕ} (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (w328243 : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ w139207 ∧ 2 * μ / k ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ) :
    ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      (min 1 w139207 ≤ μ ∧ μ ≤ w139207) ∧ 2 * μ / k ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ := by
  intro m μ h
  obtain ⟨h1, h2, h3⟩ := w328243 m μ h
  refine ⟨⟨?_, h1⟩, h2, h3⟩
  by_cases w802658 : b i m μ = 0
  · have hj0 : b j m μ ≠ 0 := by
      intro hj0
      apply h
      simp [w802658, hj0]
    exact (min_le_left _ _).trans (hsupp j m μ hj0).1.le
  · exact (min_le_left _ _).trans (hsupp i m μ w802658).1.le

end w599548

theorem w970150 (hW : w356041) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, w849085 n (b α)) (w536209 : ∀ α m μ, (b α m μ : ℝ) ≤ w139207)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (w814082 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (w328243 : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ w139207 ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    (w354103 : 0 < w139207) (E : I → w131897 → ZMod (p ^ n)) (hE : w369767 fun ω α => E α ω) :
    let x := w839212 S n b E i j
    (∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') ∧ (∀ s : ℤ, w225675 (x s) ^ 2 = w341241 p n b) ∧
    (∀ r, (N.card : ℝ) ^ 2 * w341241 p n b - 2 * N.card * w517651 p n (b i) (b j) ≤
      w225675 (v812354 p N (w072395 x) r) ^ 2) ∧
    ∀ s : ℤ, dist (v812354 p N (w072395 x) ((s : ZMod p) : OnePoint (ZMod p))) ((N.card : ℝ≥0) • x s) ≤
      2 * w139207 * T := by
  have w439582 : (Fintype.card (Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit)) : ℝ) ≤ T := by
    rw [Fintype.card_congr (w599548.v831783 hij)]; exact hcard
  have h := w159446 S (σ₀ := {x : I // x ≠ i ∧ x ≠ j}) (σ₁ := Unit) (lo := min 1 w139207) (hi := w139207) ()
    (fun α => b (w599548.v831783 hij α)) N hW hT hn w439582 (fun α => hb _) (fun α => w536209 _) (fun α => hsupp _)
    hint w814082 hk (w599548.w315629 b hsupp w328243) (lt_min one_pos w354103) (min_le_right _ _) le_rfl
    (fun α => E (w599548.v831783 hij α)) (w599548.w320273 _ hE)
  have hnorm : w341241 p n (fun α => b (w599548.v831783 hij α)) = w341241 p n b := by
    unfold w341241
    exact Fintype.sum_equiv (w599548.v831783 hij) _ _ fun _ => rfl
  dsimp only at h ⊢
  rw [w599548.w623754 S b hij hb E hE, hnorm] at h
  exact h

theorem w145539 (hW : w356041) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, w849085 n (b α)) (w536209 : ∀ α m μ, (b α m μ : ℝ) ≤ w139207)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (w814082 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (w328243 : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ w139207 ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    (w354103 : 0 < w139207) (E : I → w131897 → ZMod (p ^ n)) (hE : w369767 fun ω α => E α ω) :
    dist (v812354 p N (w072395 (w839212 S n b E i j)) OnePoint.infty)
      ((N.card : ℝ≥0) • Cone.v896483 S n b fun ω α => E (Equiv.swap i j α) ω) ≤ 2 * w139207 * T := by
  have w439582 : (Fintype.card (Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit)) : ℝ) ≤ T := by
    rw [Fintype.card_congr (w599548.v831783 hij)]; exact hcard
  have h := w406658 S (σ₀ := {x : I // x ≠ i ∧ x ≠ j}) (σ₁ := Unit) (lo := min 1 w139207) (hi := w139207) ()
    (fun α => b (w599548.v831783 hij α)) N hW hT hn w439582 (fun α => hb _) (fun α => w536209 _) (fun α => hsupp _)
    hint w814082 hk (w599548.w315629 b hsupp w328243) (lt_min one_pos w354103) (min_le_right _ _) le_rfl
    (fun α => E (w599548.v831783 hij α)) (w599548.w320273 _ hE)
  have w221939 : (Cone.v896483 S n (fun α => b (w599548.v831783 hij α)) fun ω α =>
      E (w599548.v831783 hij (Equiv.swap none (some (.inr ())) α)) ω) =
      Cone.v896483 S n b fun ω α => E (Equiv.swap i j α) ω := by
    rw [← Cone.w186621 S (w599548.v831783 hij) hb
      (w599548.w320273 (Equiv.swap i j) hE)]
    congr 1
    funext ω α
    rw [w599548.w775102]
  rw [w599548.w623754 S b hij hb E hE, w221939] at h
  exact h

end w883580.Field

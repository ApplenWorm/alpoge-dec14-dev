module

public import P.M62443
import P.M13762

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w114273
variable {V M : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M] [DecidableEq M]

set_option linter.unusedSectionVars false

theorem w229764 {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b := if_congr h rfl rfl

theorem w652092 {p : Prop} {_ : Decidable p} {a : ℚ} (h : ite p a 0 ≠ 0) : p := (ite_ne_right_iff.1 h).1

def w921824 (b : ∀ v, X v → Bool) (o : V) (S : Finset V) (m₀ : M) (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  T (fun v => (z v).1) * if b o (z o).1 then w472680 S fun v => (z v).2 else if ∀ v, (z v).2 = m₀ then 1 else 0

private def v638967 {A : Type} {n : ℕ} (b : A → Bool) (a : Fin n → A) : Finset (Fin n) := {i | b (a i)}

private theorem w292477 {A : Type} [Fintype A] {n : ℕ} (b : A → Bool) (a : Fin n → A) :
    #(v638967 b a) = w361913 b a true := by
  unfold v638967 w361913
  congr

private theorem v281767 (m₀ : M) (n n₁ : ℕ) :
    ∃ (enc : Finset (Fin n) → (Fin n → M) → Fin n₁ → M) (dec : Finset (Fin n) → (Fin n₁ → M) → Fin n → M),
      ∀ P, #P = n₁ → (∀ μ μ', enc P μ = enc P μ' ↔ ∀ i ∈ P, μ i = μ' i) ∧
        (∀ ν ν', (∀ i ∈ P, dec P ν i = dec P ν' i) ↔ ν = ν') ∧ ∀ ν, ∀ i ∉ P, dec P ν i = m₀ := by
  refine ⟨fun P μ k => if h : #P = n₁ then μ ((P.equivFinOfCardEq h).symm k) else m₀,
    fun P ν i => if h : #P = n₁ ∧ i ∈ P then ν (P.equivFinOfCardEq h.1 ⟨i, h.2⟩) else m₀,
    fun P hP => ⟨fun μ μ' => ?_, fun ν ν' => ⟨fun h => funext fun k => ?_, ?_⟩, fun ν i hi => by simp [hi]⟩⟩
  · simp only [hP, dite_true, funext_iff]
    exact ⟨fun h i hi => by simpa using h (P.equivFinOfCardEq hP ⟨i, hi⟩), fun h k => h _ (Subtype.prop _)⟩
  · simpa [hP] using h _ ((P.equivFinOfCardEq hP).symm k).2
  · rintro rfl _ _
    rfl

variable {b : ∀ v, X v → Bool} {o : V} {S : Finset V} {m₀ : M} {T : (∀ v, X v) → ℚ} {n : ℕ}

private theorem w820885 (z : ∀ v, Fin n → X v × M) :
    w857491 n (w921824 b o S m₀ T) z = w857491 n T (fun v i => (z v i).1) *
      if (∀ u ∈ S, ∀ v ∈ S, ∀ i ∈ v638967 (b o) fun i => (z o i).1, (z u i).2 = (z v i).2) ∧
        ∀ v, ∀ i ∉ v638967 (b o) fun i => (z o i).1, (z v i).2 = m₀ then 1 else 0 := by
  simp only [w857491, w921824, prod_mul_distrib]
  congr 1
  split_ifs with h
  · refine prod_eq_one fun i _ => ?_
    by_cases hi : b o (z o i).1 = true
    · rw [ite_eq_left hi, w472680, ite_eq_left fun u hu v w573381 => h.1 u hu v w573381 i (by simp [v638967, hi])]
    · rw [ite_eq_right hi, ite_eq_left fun v => h.2 v i (by simp [v638967, hi])]
  · by_contra w713276
    have h1 := fun i => prod_ne_zero_iff.1 w713276 i (mem_univ i)
    refine h ⟨fun u hu v w573381 i hi => ?_, fun v i hi => ?_⟩
    · have h2 := h1 i
      rw [ite_eq_left (by simpa [v638967] using hi), w472680] at h2
      exact w652092 h2 u hu v w573381
    · have h2 := h1 i
      rw [ite_eq_right (by simpa [v638967] using hi)] at h2
      exact w652092 h2 v

private theorem w965189 (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o)) {x : ∀ v, Fin n → X v}
    (hx : w857491 n T x ≠ 0) (v : V) : v638967 (b v) (x v) = v638967 (b o) (x o) :=
  filter_congr fun i _ => by rw [hb _ (prod_ne_zero_iff.1 hx i (mem_univ i)) v]

private theorem w429793 (wt : ∀ v, X v → ℝ) (c : ℝ) (x : ∀ v, Fin n → X v) :
    ∑ v, ∑ i, (wt v (x v i) + if v = o ∧ b v (x v i) then c else 0) =
      ∑ v, ∑ i, wt v (x v i) + #(v638967 (b o) (x o)) * c := by
  simp only [sum_add_distrib]
  congr 1
  rw [sum_eq_single o (fun v _ w573381 => by simp [w573381]) (by simp)]
  simp [v638967, ← sum_filter]

theorem w630459 (h0 : T ≠ 0) : w921824 b o S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun v => (x v, m₀), by simpa [w921824, w472680] using hx⟩

private theorem w233663 (n₁ : ℕ) :
    Real.log (Fintype.card (Fin n₁ → M)) = n₁ * Real.log (Fintype.card M) := by simp

private theorem w936227 (φ : w315049 V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.w167355 (w921824 b o S m₀ T) (fun v a => wt v a.1) ≤
      φ.w167355 T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0 := by
  have : Nonempty M := ⟨m₀⟩
  refine φ.w182352 (w630459 h0) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := w906849 hz
  set τ : ∀ v, X v → ℕ := fun v => w361913 Prod.fst (z v)
  set n₁ := #(v638967 (b o) fun i => (z o i).1) with hn₁
  obtain ⟨enc, _, w195095⟩ := v281767 m₀ n n₁
  have w998640 (x : ∀ v, Fin n → X v × M) (hx : ∀ v, w361913 (fun a => a) (x v) = σ v) :
      v804236 (fun _ a => a) T n τ (fun v i => (x v i).1) = w857491 n T fun v i => (x v i).1 :=
    w073928 _ _ fun v => w752577 Prod.fst ((hx v).trans (hσ v).symm)
  have hτ : v804236 (fun _ a => a) T n τ (fun v i => (z v i).1) ≠ 0 := by
    have h1 := w680411 hz
    rw [w820885] at h1
    exact w998640 z hσ ▸ left_ne_zero_of_mul h1
  have hτ' : v804236 (fun _ a => a) T n τ ≠ 0 := Function.ne_iff.2 ⟨_, hτ⟩
  have hres : w356815 (v804236 (fun _ a => a) (w921824 b o S m₀ T) n σ)
      (w595371 (v804236 (fun _ a => a) T n τ) (w472680 (A := Fin n₁ → M) S)) := by
    refine w235441 (fun v a => (fun i => (a i).1, enc (v638967 (b v) fun i => (a i).1) fun i => (a i).2))
      (fun v a => w361913 (fun a => a) a = σ v ∧ ∀ i ∉ v638967 (b v) fun i => (a i).1, (a i).2 = m₀)
      (fun x hx => ?_) fun x hx => ?_
    · rw [w073928 _ _ fun v => (hx v).1, w820885, w595371, w998640 x fun v => (hx v).1]
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun w713276 => ?_)
      have hm := w965189 hb w713276
      have hcard : #(v638967 (b o) fun i => (x o i).1) = n₁ := by
        rw [hn₁, w292477, w292477]
        exact congrFun (w752577 (fun a : X o × M => b o a.1) ((hx o).1.trans (hσ o).symm)) true
      simp only [w472680, hm, (w195095 _ hcard).1]
      exact w229764 (and_iff_left fun v => hm v ▸ (hx v).2)
    · by_contra w713276
      have h1 := w680411 w713276
      rw [w820885] at h1
      exact hx fun v => ⟨w906849 w713276 v, w965189 hb (left_ne_zero_of_mul h1) v ▸
        (ite_ne_right_iff.1 (right_ne_zero_of_mul h1)).1.2 v⟩
  have h1 := φ.mono hres hp
  have h2 := φ.w259158 (fun _ a => a)
    (fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) T n τ hτ'
  rw [φ.unit S hτ', w233663] at h1
  rw [w401327 _ (w906849 hτ), w429793] at h2
  rw [w401327 _ hσ]
  linarith

private theorem w713930 (φ : w315049 V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    (φ.w167355 T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) ≤
      φ.w167355 (w921824 b o S m₀ T) fun v a => wt v a.1 := by
  have : Nonempty M := ⟨m₀⟩
  refine φ.w182352 h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hτ := w906849 hz
  set n₁ := #(v638967 (b o) (z o)) with hn₁
  obtain ⟨_, dec, w195095⟩ := v281767 m₀ n n₁
  have h1 := φ.unit (M := Fin n₁ → M) S hp
  have h2 := φ.w616904 (T := w921824 b o S m₀ T) (wt := fun v a => wt v a.1) (w := w287727 wt τ)
    (R := w595371 (v804236 (fun _ a => a) T n τ) (w472680 (A := Fin n₁ → M) S))
    (fun v a i => (a.1 i, dec (v638967 (b v) a.1) a.2 i)) (fun v a => w361913 (fun a => a) a.1 = τ v)
    (fun x hx => ?_) (fun x hx => by rw [w595371, w202643 _ T hx, zero_mul])
    (fun x hx => (w401327 wt hx).le) (w085598 hp (w842208 S))
  · rw [w233663] at h1
    rw [w401327 _ hτ, w429793, ← w401327 wt hτ]
    linarith
  · rw [w595371, w073928 _ T hx, w820885]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun w713276 => ?_)
    have hm := w965189 hb w713276
    have hcard : #(v638967 (b o) (x o).1) = n₁ := by
      refine Eq.trans ?_ hn₁.symm
      rw [w292477, w292477, w752577 (b o) ((hx o).trans (hτ o).symm)]
    simp only [w472680, hm, (w195095 _ hcard).2.1]
    exact w229764 (and_iff_left fun v => (w195095 _ hcard).2.2 _).symm

theorem w210882 (φ : w315049 V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.w167355 (w921824 b o S m₀ T) (fun v a => wt v a.1) =
      φ.w167355 T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0 :=
  le_antisymm (w936227 φ h0 hb wt) (w713930 φ h0 hb wt)

end w357961.v174784.w114273

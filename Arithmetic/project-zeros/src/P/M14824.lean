module

public import P.M62443
import P.M13762

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w114273
variable {V M : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M]

set_option linter.unusedSectionVars false

theorem w229764 {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b :=
  if_congr h rfl rfl

theorem w652092 {p : Prop} {_ : Decidable p} {a : ℚ} (h : ite p a 0 ≠ 0) : p :=
  (ite_ne_right_iff.1 h).1

def w921824 (b : ∀ v, X v → Bool) (o : V) (S : Finset V) (m₀ : M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × M) : ℚ :=
  T (fun v => (z v).1) * if b o (z o).1 then w472680 S fun v => (z v).2 else
    if ∀ v, (z v).2 = m₀ then 1 else 0

private def v638967 {A : Type} {n : ℕ} (b : A → Bool) (a : Fin n → A) : Finset (Fin n) :=
  {i | b (a i)}

private theorem v281767 (m₀ : M) (n n₁ : ℕ) :
    ∃ (enc : Finset (Fin n) → (Fin n → M) → Fin n₁ → M)
      (dec : Finset (Fin n) → (Fin n₁ → M) → Fin n → M),
      ∀ P, #P = n₁ → (∀ μ μ', enc P μ = enc P μ' ↔ ∀ i ∈ P, μ i = μ' i) ∧
        (∀ ν ν', (∀ i ∈ P, dec P ν i = dec P ν' i) ↔ ν = ν') ∧ ∀ ν, ∀ i ∉ P, dec P ν i = m₀ := by
  classical
  refine ⟨fun P μ j => if h : #P = n₁ then μ ((P.equivFinOfCardEq h).symm j) else m₀,
    fun P ν i => if h : #P = n₁ then (if hi : i ∈ P then ν (P.equivFinOfCardEq h ⟨i, hi⟩) else m₀)
      else m₀, fun P hP => ?_⟩
  simp only [dif_pos hP, funext_iff]
  refine ⟨fun μ μ' => ⟨fun h i hi => by simpa using h (P.equivFinOfCardEq hP ⟨i, hi⟩),
    fun h j => h _ ((P.equivFinOfCardEq hP).symm j).2⟩, fun ν ν' => ⟨fun h j => ?_,
    fun h i _ => by simp [h]⟩, fun ν i hi => by simp [hi]⟩
  simpa using h _ ((P.equivFinOfCardEq hP).symm j).2

variable {b : ∀ v, X v → Bool} {o : V} {S : Finset V} {m₀ : M} {T : (∀ v, X v) → ℚ} {n : ℕ}

private theorem w820885 (z : ∀ v, Fin n → X v × M) :
    w857491 n (w921824 b o S m₀ T) z = w857491 n T (fun v i => (z v i).1) *
      if (∀ u ∈ S, ∀ v ∈ S, ∀ i ∈ v638967 (b o) fun i => (z o i).1, (z u i).2 = (z v i).2) ∧
        ∀ v, ∀ i ∉ v638967 (b o) fun i => (z o i).1, (z v i).2 = m₀ then 1 else 0 := by
  simp only [w857491, w921824, w472680, prod_mul_distrib, v638967, mem_filter, mem_univ, true_and]
  congr 1
  split_ifs with hc
  · refine prod_eq_one fun i _ => ?_
    by_cases hi : b o (z o i).1
    · rw [ite_eq_left hi]; exact ite_eq_left fun u hu v w573381 => hc.1 u hu v w573381 i hi
    · rw [ite_eq_right hi]; exact ite_eq_left fun v => hc.2 v i hi
  · by_contra h
    have h' := fun i => prod_ne_zero_iff.1 h i (mem_univ i)
    refine hc ⟨fun u hu v w573381 i hi => ?_, fun v i hi => ?_⟩
    · have := h' i; rw [ite_eq_left hi] at this; exact w652092 this u hu v w573381
    · have := h' i; rw [ite_eq_right hi] at this; exact w652092 this v

private theorem w965189 (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o)) {x : ∀ v, Fin n → X v}
    (hx : w857491 n T x ≠ 0) (v : V) : v638967 (b v) (x v) = v638967 (b o) (x o) := by
  unfold v638967
  exact filter_congr fun i _ => by rw [hb _ (prod_ne_zero_iff.1 hx i (mem_univ i)) v]

private theorem w011649 (φ : w315049 V) (wt : ∀ v, X v → ℝ) {τ : ∀ v, X v → ℕ}
    {x : ∀ v, Fin n → X v} (h : ∀ v, w361913 (fun a => a) (x v) = τ v) :
    w287727 (fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) τ =
      w287727 wt τ + #(v638967 (b o) (x o)) * (φ.g S * Real.log (Fintype.card M)) := by
  rw [w401327 _ h, w401327 _ h]
  simp only [sum_add_distrib]
  congr 1
  rw [sum_eq_single o (fun v _ w573381 => by simp [w573381]) (by simp)]
  simp [v638967, ← sum_filter]

private theorem w753009 [Nonempty M] (φ : w315049 V) {Y : V → Type} [∀ v, Fintype (Y v)]
    {R : (∀ v, Y v) → ℚ} (h : R ≠ 0) (k : ℕ) : φ.val (w595371 R (w472680 (A := Fin k → M) S)) =
      φ.val R + k * (φ.g S * Real.log (Fintype.card M)) := by
  rw [φ.unit S h, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]; ring

private theorem w434795 {A B : Type} [Fintype A] [Fintype B] (f : A → B) (c : B → Bool)
    {a a' : Fin n → A} (h : w361913 (fun x => x) a = w361913 (fun x => x) a') :
    #(v638967 c fun i => f (a i)) = #(v638967 c fun i => f (a' i)) := by
  have := congrFun (w752577 (fun x => c (f x)) h) true
  unfold w361913 at this; unfold v638967; convert this

theorem w630459 (h0 : T ≠ 0) : w921824 b o S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun v => (x v, m₀), by simpa [w921824, w472680] using hx⟩

theorem w210882 (φ : w315049 V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.w167355 (w921824 b o S m₀ T) (fun v a => wt v a.1) =
      φ.w167355 T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M)
        else 0 := by
  classical
  haveI : Nonempty M := ⟨m₀⟩
  refine le_antisymm (φ.w182352 (w630459 h0) fun n σ hσ => ?_)
    (φ.w182352 h0 fun n τ hτ => ?_)
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 hσ
    have hzt := w906849 hz
    have hx : ∀ v, w361913 (fun a => a) (fun i => (z v i).1) = w361913 Prod.fst (z v) := fun _ => rfl
    rw [w073928 _ _ hzt, w820885] at hz
    have hK : v804236 (fun _ a => a) T n (fun v => w361913 Prod.fst (z v)) ≠ 0 :=
      Function.ne_iff.2 ⟨_, by rw [w073928 _ _ hx]; exact left_ne_zero_of_mul hz⟩
    obtain ⟨enc, dec, w195095⟩ := v281767 m₀ n #(v638967 (b o) fun i => (z o i).1)
    have := φ.mono (w235441 (R := v804236 (fun _ a => a) (w921824 b o S m₀ T) n σ)
      (T := w595371 (v804236 (fun _ a => a) T n fun v => w361913 Prod.fst (z v)) (w472680 (A := Fin _ → M) S))
      (fun v a => (fun i => (a i).1, enc (v638967 (b v) fun i => (a i).1) fun i => (a i).2))
      (fun v a => w361913 (fun a => a) a = σ v ∧ ∀ i ∉ v638967 (b v) (fun i => (a i).1), (a i).2 = m₀)
      (fun y hy => ?hR) (fun y hy => ?w221876)) hσ
    case hR =>
      simp only [w595371]
      rw [w073928 _ _ fun v => (hy v).1, w820885,
        w073928 (fun _ a => a) T (z := fun v i => (y v i).1)
          fun v => w752577 Prod.fst ((hy v).1.trans (hzt v).symm)]
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun w285138 => ?_)
      have hm := w965189 hb w285138
      have hc := w195095 _ (w434795 Prod.fst (b o) ((hy o).1.trans (hzt o).symm))
      unfold w472680; beta_reduce
      refine w229764 ⟨fun h u hu v w573381 => ?_, fun h => ⟨fun u hu v w573381 => ?_,
        fun v i hi => (hy v).2 i (by rwa [hm v])⟩⟩
      · rw [hm u, hm v]; exact (hc.1 _ _).2 (h.1 u hu v w573381)
      · have := h u hu v w573381; rw [hm u, hm v] at this; exact (hc.1 _ _).1 this
    case w221876 =>
      by_cases ht : ∀ v, w361913 (fun a => a) (y v) = σ v
      · rw [w073928 _ _ ht, w820885]
        by_cases w285138 : w857491 n T (fun v i => (y v i).1) = 0
        · rw [w285138, zero_mul]
        refine mul_eq_zero_of_right _ (ite_eq_right fun h => hy fun v => ⟨ht v, fun i hi => ?_⟩)
        exact h.2 v i (by rwa [← w965189 hb w285138 v])
      · exact w202643 _ _ ht
    refine le_trans ?_ (φ.w259158 (fun _ a => a) _ T n _ hK)
    rw [w753009 φ hK] at this
    rw [w011649 φ wt hx, w401327 _ hzt, w401327 wt hx]
    linarith
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 hτ
    have hzt := w906849 hz
    obtain ⟨enc, dec, w195095⟩ := v281767 m₀ n #(v638967 (b o) (z o))
    refine Eq.trans_le ?eq (φ.w616904
      (R := w595371 (v804236 (fun _ a => a) T n τ) (w472680 (A := Fin #(v638967 (b o) (z o)) → M) S))
      (fun v a i => (a.1 i, dec (v638967 (b v) a.1) a.2 i)) (fun v a => w361913 (fun a => a) a.1 = τ v)
      (fun x hx => ?hR) (fun x hx => ?w221876) (fun x hx => (w401327 wt hx).le)
      (w085598 hτ (w842208 S)))
    case eq => rw [w011649 φ wt hzt, w753009 φ hτ]; ring
    case hR =>
      simp only [w595371]
      rw [w073928 _ _ hx, w820885]
      dsimp only
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun h0x => ?_)
      have hm := w965189 hb h0x
      have hc := w195095 _ (w434795 (fun a => a) (b o) (Eq.trans (hx o) (hzt o).symm))
      unfold w472680; beta_reduce
      refine w229764 ⟨fun h => ⟨fun u hu v w573381 i _ => by rw [hm u, hm v, h u hu v w573381],
        fun v i hi => by rw [hm v]; exact hc.2.2 _ i hi⟩, fun h u hu v w573381 => (hc.2.1 _ _).1 ?_⟩
      intro i hi
      have := h.1 u hu v w573381 i hi
      rwa [hm u, hm v] at this
    case w221876 =>
      simp only [w595371]
      rw [w202643 _ _ hx, zero_mul]

end w357961.v174784.w114273

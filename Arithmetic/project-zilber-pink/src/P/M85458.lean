module

public import P.M71925
public import P.M88880
public import P.M04606
public import P.M03106
public import P.M70893
public import P.M49789

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.w769942
open w357961 w357961.w080701 w903466 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w357961.w560388.w911996 D)
  {n : ℕ} {T w139207 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

omit [W.IsDense] in
theorem w302132 {Γ Δ : Type} {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : w704569 Z Z') {y : W.M.F} (hy : v050344 Z y) :
    v050344 Z' y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem w161581 {Γ Δ Θ : Type} {A : w131897 → Γ} {B : w131897 → Δ} {C : w131897 → Θ} (h : w704569 A B)
    (h' : w704569 B C) : w704569 A C :=
  fun ω ω' hω => h ω ω' (h' ω ω' hω)

def w293544 {G Θ : Type} [Zero G] (e : w131897 → σ₁ → G) (Z₁ : w131897 → Θ) (c : σ₁) : w131897 → (σ₁ → G) × Θ :=
  fun ω => ((fun b' => if b' = c then 0 else e ω b'), Z₁ ω)

theorem w136919 {G Θ : Type} [Fintype G] [Zero G] [Fintype Θ] {e : w131897 → σ₁ → G} {Z₁ : w131897 → Θ}
    (h : w369767 (v908891 e Z₁)) (c : σ₁) : Indep (fun ω => e ω c) (w293544 e Z₁ c) := by
  classical
  let f : (σ₁ → G) × Θ → G × (({b' // b' ≠ c} → G) × Θ) := fun x => (x.1 c, (fun b => x.1 b, x.2))
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨g, θ⟩ ⟨g', θ'⟩ hgg
      simp only [f, Prod.mk.injEq] at hgg
      obtain ⟨h1, h2, h3⟩ := hgg
      refine Prod.ext (funext fun b => ?_) h3
      by_cases hb : b = c
      · subst hb; exact h1
      · exact congrFun h2 ⟨b, hb⟩
    · rintro ⟨a, g, θ⟩
      refine ⟨(fun b => if hb : b = c then a else g ⟨b, hb⟩, θ), ?_⟩
      refine Prod.ext (by simp [f]) (Prod.ext (funext fun b => by simp [f, b.2]) rfl)
  have hu : w369767 (v908891 (fun ω => e ω c) (fun ω => ((fun b : {b' // b' ≠ c} => e ω b), Z₁ ω))) :=
    w063112.w523873 h (Equiv.ofBijective f hf)
  have hi := (w250976.1 hu).2.2
  refine Indep.mono hi (w063112.w656511 _) ?_
  intro ω ω' hω
  simp only [Prod.mk.injEq] at hω
  obtain ⟨h1, h2⟩ := hω
  simp only [w293544, Prod.mk.injEq]
  refine ⟨funext fun b' => ?_, h2⟩
  by_cases hb : b' = c
  · simp [hb]
  · simp only [hb, ite_false]; exact congrFun h1 ⟨b', hb⟩

omit [Fintype σ₁] in
theorem w524651 {G Θ : Type} [Zero G] (e : w131897 → σ₁ → G) (Z₁ : w131897 → Θ) (c : σ₁) :
    w704569 (v908891 (fun ω => e ω c) (w293544 e Z₁ c)) (v908891 e Z₁) ∧
      w704569 (v908891 e Z₁) (v908891 (fun ω => e ω c) (w293544 e Z₁ c)) := by
  classical
  constructor
  · intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    show (e ω c, w293544 e Z₁ c ω) = (e ω' c, w293544 e Z₁ c ω')
    simp only [w293544, hω.1, hω.2]
  · intro ω ω' hω
    simp only [w293544, Prod.mk.injEq] at hω
    obtain ⟨h1, h2, h3⟩ := hω
    simp only [Prod.mk.injEq, h3, and_true]
    funext b'
    by_cases hb : b' = c
    · subst hb; exact h1
    · have := congrFun h2 b'; simpa [hb] using this

open Classical in
theorem w925308 (hW : w356041) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, w849085 n (b α)) (w536209 : ∀ α m μ, (b α m μ : ℝ) ≤ w139207)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (w814082 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card) (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ w139207)
    {τ : ℝ} (hτ : 0 ≤ τ) (w242877 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    {M : ℕ} [NeZero M] {w743383 w700772 : Type} [Fintype w743383] [Fintype w700772] (X : w131897 → ZMod M) (T₀ : w131897 → w743383) (T₁ : w131897 → w700772)
    (w029736 : w369767 fun ω => (X ω, T₀ ω, T₁ ω)) (hM : (M : ℝ) ≤ Real.exp T)
    (w796717 : (Fintype.card w743383 : ℝ) ≤ Real.exp T) (w882960 : (Fintype.card w700772 : ℝ) ≤ Real.exp T)
    (V : Option (σ₀ ⊕ σ₁) → w131897 → ℤ) (hV : V none = w136914 X)
    (w846249 : ∀ a, Loc (V (some (.inl a))) ∧ w704569 (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ w704569 (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod (p ^ n)) (hE : w098394 τ E V) :
    ∃ (E' : Option (σ₀ ⊕ σ₁) → w131897 → ZMod (p ^ n)) (Δ : Type) (Z : w131897 → Δ), (w369767 fun ω α => E' α ω) ∧
      Indep (E' (some (.inr j))) Z ∧
      (∀ b' : σ₁, b' ≠ j → ∃ (Δ' : Type) (Z' : w131897 → Δ'), Indep (E' (some (.inr b'))) Z' ∧
        w704569 (v908891 (E' (some (.inr b'))) Z') (v908891 (E' (some (.inr j))) Z) ∧
        w704569 (v908891 (E' (some (.inr j))) Z) (v908891 (E' (some (.inr b'))) Z')) ∧
      w225675 (Cone.w784561 N (w072395 (w839212 S n b E none (some (.inr j))))) ^ 2 ≤
        w225675 (Cone.w784561 N (w072395 (w839212 S n b E' none (some (.inr j))))) ^ 2 +
          10 ^ 3 * w139207 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * w176568 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) ∧
      w225675 (Cone.w784561 (insert OnePoint.infty N) (Function.update (w072395 (w839212 S n b E' none (some (.inr j))))
              OnePoint.infty (hi.toNNReal • w851296 W (v908891 (E' (some (.inr j))) Z)))) ^ 2 -
              10 ^ 3 * w139207 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * w176568 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) ≤
        w225675 (Cone.w784561 (insert OnePoint.infty N) (Function.update (w072395 (w839212 S n b E none (some (.inr j))))
          OnePoint.infty (hi.toNNReal • w851296 W T₁))) ^ 2 := by
  classical
  have w354103 : 0 ≤ w139207 := by linarith
  set φ := w176568 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) with w121837
  have hφ : 0 ≤ φ := Real.sqrt_nonneg _
  clear_value φ
  have w069565 : v780494 (fun ω => w136914 (v156606 X (fun ω => (0 : ℤ) * V (some (.inr j)) ω)) ω ≠
      w136914 X ω + (0 : ℤ) * V (some (.inr j)) ω) ≤ τ := by
    rw [w063112.w030168]
    · exact hτ
    · intro ω
      simp only [ne_eq, zero_mul, add_zero, not_not]
      unfold v156606 w136914
      simp
  obtain ⟨R₀, R₁, R₂, E'', Z₀, Z₁, Z₂, w286941, w248979, w005286, w531711, w800729, hf1, w092974, -, -⟩ :=
    w293930 j X T₀ T₁ w029736 V hV w846249 hV₁ E hE 0 w069565
  set e : w131897 → σ₁ → ZMod (p ^ n) := fun ω b' => E'' (some (.inr b')) ω with he
  have hC : w369767 (v908891 e Z₁) := w063112.w949131 (w063112.w949131 w531711)
  set w182391 : w131897 → (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) × ZMod M × w743383 × w700772 :=
    fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω) with w272961
  have w147243 : w369767 R₁ := w063112.w949131 (w063112.w949131 w286941)
  have w504359 : w704569 R₁ (fun ω => (R₂ ω, R₀ ω, R₁ ω)) := by
    intro ω ω' h; simp only [Prod.mk.injEq] at h; exact h.2.2
  have w122067 : w704569 T₁ w182391 := by
    intro ω ω' h; simp only [w272961, Prod.mk.injEq] at h; exact h.2.2.2
  have w429363 : Indep w182391 R₁ := Indep.mono w248979 (w063112.w656511 _) w504359
  have hTR : Indep T₁ R₁ := Indep.mono w248979 w122067 w504359
  have w756300 : Loc T₁ := Loc.w966344 w429363.1 w122067
  have hfix : ∀ v ∈ N, v050344 w182391 (w072395 (w839212 S n b E none (some (.inr j))) v) := by
    intro v w573381
    induction v using OnePoint.rec with
    | infty => exact absurd w573381 w814082
    | coe v0 =>
      show v050344 w182391 (w839212 S n b E none (some (.inr j)) (v0.val : ℤ))
      have hu := w259887 (i := (none : Option (σ₀ ⊕ σ₁))) (j := some (.inr j)) (by simp) hE.1
        (((v0.val : ℤ) : ZMod (p ^ n)))
      refine w302132 ?_ (Cone.w320221 S hb hu)
      intro ω ω' h
      simp only [w272961, Prod.mk.injEq] at h
      funext α
      simp only [w026286, Function.update_apply]
      split_ifs with hα
      · show E none ω + _ * E (some (.inr j)) ω = E none ω' + _ * E (some (.inr j)) ω'
        rw [congrFun h.1 none, congrFun h.1 (some (.inr j))]
      · exact congrFun h.1 α
  have w707145 : w851296 W (v908891 (E'' (some (.inr j))) (w293544 e Z₁ j)) = w851296 W (v908891 T₁ R₁) :=
    w715882 (w161581 (w524651 e Z₁ j).1 hf1) (w161581 w092974 (w524651 e Z₁ j).2)
  have w143865 : 0 ≤ (n : ℝ) * Real.log p := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have w595072 : (Fintype.card σ₁ : ℝ) ≤ T := by
    refine le_trans ?_ hcard
    exact_mod_cast Fintype.card_le_of_injective (fun b' => some (Sum.inr b'))
      (fun x y h => by simpa using h)
  have w817782 : Real.log (Fintype.card (σ₁ → ZMod (p ^ n))) ≤ T ^ 2 := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
    have : (Fintype.card σ₁ : ℝ) * (n * Real.log p) ≤ T * T :=
      mul_le_mul w595072 hn w143865 (by linarith)
    nlinarith
  have w921091 : H R₁ ≤ T ^ 2 := (w340130 w147243.1).trans w817782
  have w908338 : H (v908891 T₁ R₁) ≤ 2 * T ^ 2 := by
    have h1 := w340130 (Loc.v908891 w756300 w147243.1)
    have : Nonempty w700772 := ⟨T₁ (Classical.arbitrary w131897)⟩
    have hpos : (0 : ℝ) < Fintype.card w700772 := by exact_mod_cast Fintype.card_pos
    have w842435 : (0 : ℝ) < Fintype.card (σ₁ → ZMod (p ^ n)) := by exact_mod_cast Fintype.card_pos
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul hpos.ne' w842435.ne'] at h1
    have h2 : Real.log (Fintype.card w700772) ≤ T := by
      calc Real.log (Fintype.card w700772) ≤ Real.log (Real.exp T) := Real.log_le_log hpos w882960
        _ = T := Real.log_exp T
    nlinarith
  have hu : w225675 (hi.toNNReal • w851296 W (v908891 T₁ R₁)) ≤ 2 * w139207 * T := by
    rw [w889675]
    have hF : w225675 (w851296 W (v908891 T₁ R₁)) ≤ 2 * T := by
      have h1 := w761826 (W := W) (Loc.v908891 w756300 w147243.1)
      have h0 : 0 ≤ w225675 (w851296 W (v908891 T₁ R₁)) := dist_nonneg
      nlinarith
    have hhi : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
    rw [hhi]
    have h0 : 0 ≤ w225675 (w851296 W (v908891 T₁ R₁)) := dist_nonneg
    nlinarith
  have w532320 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have w944431 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have w831995 : ∀ (s : ZMod (p ^ n)) α, v780494 (fun ω => w026286 E'' none (some (.inr j)) s α ω ≠
      w026286 E none (some (.inr j)) s α ω) ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ := by
    intro s α; simpa [ne_comm] using w800729 s α
  refine ⟨E'', _, w293544 e Z₁ j, w005286, w136919 hC j,
    fun b' _ => ⟨_, w293544 e Z₁ b', w136919 hC b',
      w161581 (w524651 e Z₁ b').1 (w524651 e Z₁ j).2,
      w161581 (w524651 e Z₁ j).1 (w524651 e Z₁ b').2⟩, ?_, ?_⟩
  ·
    have h1 := w579838 S j b hT hn hcard hb w536209 w354103 hτ w242877 E E'' hE.1 w005286 w800729 N 0
      (by rw [show w225675 (0 : W.M.F) = 0 from dist_self _]; positivity)
    have e1 : ∀ E₀ : Option (σ₀ ⊕ σ₁) → w131897 → ZMod (p ^ n),
        Function.update (w072395 (w839212 S n b E₀ none (some (.inr j)))) OnePoint.infty 0 =
          w072395 (w839212 S n b E₀ none (some (.inr j))) := fun _ => Function.update_eq_self_iff.2 rfl
    rw [e1, e1, ← w121837] at h1
    have hB : 0 ≤ w139207 ^ 2 := sq_nonneg _
    have s1 : w139207 ^ 2 * T ^ 2 * φ ≤ w139207 ^ 2 * T ^ 4 * φ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w944431 hB) hφ
    have w624511 : (N.card : ℝ) ^ 2 * (w139207 ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (w139207 ^ 2 * T ^ 4 * φ) :=
      mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
    have hX : 0 ≤ (N.card : ℝ) ^ 2 * (w139207 ^ 2 * T ^ 4 * φ) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg (by linarith) 4)) hφ)
    have hY : 0 ≤ w139207 ^ 2 * T ^ 4 := by positivity
    have e2 : 16 * (N.card : ℝ) ^ 2 * w139207 ^ 2 * T ^ 2 * φ = 16 * ((N.card : ℝ) ^ 2 * (w139207 ^ 2 * T ^ 2 * φ)) := by
      ring
    have w694113 : 10 ^ 3 * w139207 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
        10 ^ 3 * (w139207 ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (w139207 ^ 2 * T ^ 4 * φ)) := by ring
    rw [e2] at h1
    rw [w694113]
    linarith
  ·
    rw [w707145]
    have h2 := w579838 S j b hT hn hcard hb w536209 w354103 hτ w242877 E'' E w005286 hE.1 w831995 (insert OnePoint.infty N)
      _ hu
    rw [← w121837, Finset.card_insert_of_notMem w814082] at h2
    have h3 := w700449 w814082 (w072395 (w839212 S n b E none (some (.inr j)))) w756300 w147243 w429363 hTR
      hfix w122067 hi.toNNReal
    have hhi : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
    rw [hhi] at h3
    have h4 : hi ^ 2 * H R₁ ≤ w139207 ^ 2 * T ^ 2 := by
      have : hi ^ 2 ≤ w139207 ^ 2 := by nlinarith
      calc hi ^ 2 * H R₁ ≤ hi ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left w921091 (sq_nonneg _)
        _ ≤ w139207 ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have h5 : 16 * ((N.card : ℝ) + 1) ^ 2 * w139207 ^ 2 * T ^ 2 * φ + w139207 ^ 2 * T ^ 2 ≤
        10 ^ 3 * w139207 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) := by
      have hB : 0 ≤ w139207 ^ 2 := sq_nonneg _
      have w058584 : ((N.card : ℝ) + 1) ^ 2 ≤ 2 * N.card ^ 2 := by
        have h0 := mul_nonneg (sub_nonneg.2 w532320) (by linarith : (0 : ℝ) ≤ N.card + 1)
        have w574061 : 2 * (N.card : ℝ) ^ 2 - ((N.card : ℝ) + 1) ^ 2 = ((N.card : ℝ) - 3) * ((N.card : ℝ) + 1) + 2 := by
          ring
        linarith
      have hA : 0 ≤ w139207 ^ 2 * T ^ 2 * φ := mul_nonneg (mul_nonneg hB (sq_nonneg _)) hφ
      have s0 : w139207 ^ 2 * T ^ 2 ≤ w139207 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left w944431 hB
      have s1 : w139207 ^ 2 * T ^ 2 * φ ≤ w139207 ^ 2 * T ^ 4 * φ := mul_le_mul_of_nonneg_right s0 hφ
      have s2 : ((N.card : ℝ) + 1) ^ 2 * (w139207 ^ 2 * T ^ 2 * φ) ≤ 2 * N.card ^ 2 * (w139207 ^ 2 * T ^ 2 * φ) :=
        mul_le_mul_of_nonneg_right w058584 hA
      have w624511 : (N.card : ℝ) ^ 2 * (w139207 ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (w139207 ^ 2 * T ^ 4 * φ) :=
        mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
      have hX : 0 ≤ (N.card : ℝ) ^ 2 * (w139207 ^ 2 * T ^ 4 * φ) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg (by linarith) 4)) hφ)
      have e2 : 16 * ((N.card : ℝ) + 1) ^ 2 * w139207 ^ 2 * T ^ 2 * φ + w139207 ^ 2 * T ^ 2 =
          16 * (((N.card : ℝ) + 1) ^ 2 * (w139207 ^ 2 * T ^ 2 * φ)) + w139207 ^ 2 * T ^ 2 := by ring
      have w694113 : 10 ^ 3 * w139207 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
          10 ^ 3 * (w139207 ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (w139207 ^ 2 * T ^ 4 * φ)) := by ring
      have w033666 : 2 * (N.card : ℝ) ^ 2 * (w139207 ^ 2 * T ^ 2 * φ) = 2 * ((N.card : ℝ) ^ 2 * (w139207 ^ 2 * T ^ 2 * φ)) := by
        ring
      have hY : 0 ≤ w139207 ^ 2 * T ^ 4 := mul_nonneg hB (pow_nonneg (by linarith) 4)
      rw [e2, w694113]
      rw [w033666] at s2
      linarith
    push_cast at h2
    linarith

end w883580.w769942

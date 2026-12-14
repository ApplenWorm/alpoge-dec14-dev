module
public import P.M95527

@[expose] public section

noncomputable section
namespace w439130
open v896959

theorem w673368.w165908.mono {T : w673368} {J₀ Q J₁ Q₁ : ℕ} (h : T.w165908 J₀ Q) (w513829 : J₀ ≤ J₁) (hQ : Q ≤ Q₁) :
    T.w165908 J₁ Q₁ := by
  intro J hJ' y hy
  refine h J (le_trans (Nat.cast_le.2 w513829) hJ') y ⟨hy.zero, hy.adm, fun v w573381 l => le_trans ?_ (hy.small v w573381 l), hy.wt, hy.w031609⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))

def w574104 (w468242 : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∃ 𝒯 : List w673368, (∀ T ∈ 𝒯, T.v855993 ∧ T.k ≤ w468242 k) ∧
      ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.w165908 J₀ Q) → v285448 ι κ φ n s k ((J₀ + Q + 1) * w468242 k) ((Q + 1) * w468242 k)

def w872128 (w949398 : ℕ → ℕ) : Prop :=
  (∀ k, k ^ 2 ≤ w949398 k) ∧
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → v285448 (ι × Fin d) (κ × Fin d) Unit n s (w949398 k) J₀ Q →
    w763284 d ι κ n s k J₀ ((Q + 1) * w949398 k)

def w975204 : Prop := ∃ (s : ℕ) (w187845 kf : ℕ → ℕ), Computable w187845 ∧ Computable kf ∧ ∀ l, w117238 s l (w187845 l) (kf l)

theorem w319605 : ∃ s : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, w117238 s l m κ :=
  w357961.w560388.w846893.w626513

theorem w875755 {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    Fintype.card (v574918 r) ≤ w500368 d r s l m κ ∧ 7 ≤ w500368 d r s l m κ ∧ d + 1 ≤ w500368 d r s l m κ ∧ m + 1 ≤ w500368 d r s l m κ := by
  have h1 : m + 1 ≤ w355979 m * (l + s + 1) + w354531 d κ (d + 1) := by
    have : m + 1 ≤ w355979 m := by unfold w355979; nlinarith
    nlinarith [Nat.zero_le (w354531 d κ (d + 1)), Nat.zero_le (w355979 m * (l + s))]
  have h2 : 4 ≤ r ^ 2 := by nlinarith
  have h3 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h4 : Fintype.card (v574918 r) = 11 + (3 + 3 * (r ^ 2 + 1)) := by simp
  obtain ⟨X, hX⟩ : ∃ X, X = w355979 m * (l + s + 1) + w354531 d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = r ^ 2 := ⟨_, rfl⟩
  rw [w500368, h4, h3, ← hX, ← hy]
  rw [← hX] at h1
  rw [← hy] at h2
  have h5 : 100 * d * (y * y) ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_right _ (by omega)
  have w911673 : y * y ≤ d * (y * y) := Nat.le_mul_of_pos_left _ hd
  have h7 : d ≤ d * (y * y) := Nat.le_mul_of_pos_right _ (by positivity)
  have w376869 : X ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_left _ (by positivity)
  have w004267 : 4 * y ≤ y * y := Nat.mul_le_mul_right _ h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem w619629 (d t : ℕ) : 2 ≤ w807948 d t := by
  have : 0 < 2 ^ (d + 2) := by positivity
  unfold w807948
  nlinarith

theorem w209850 {w468242 w949398 : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (hC : w574104 w468242) (hO : w872128 w949398) (hF : w797187 cF)
    (hA : w292731) (hG : w198344) {s m κ d t : ℕ} (hd : 1 ≤ d) (hc : w117238 s (w900349 s d t) m κ) :
    ∃ 𝒯 : List w673368, (∀ T ∈ 𝒯, T.v855993 ∧ T.k ≤ w468242 (w949398 (w500368 d (w807948 d t) s (w900349 s d t) m κ))) ∧
      ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.w165908 J₀ Q) → w351061.w588642 d (1 / (t + 1)) (w466947 cF d t
        ((J₀ + Q + 1) * w468242 (w949398 (w500368 d (w807948 d t) s (w900349 s d t) m κ)))
        (((Q + 1) * w468242 (w949398 (w500368 d (w807948 d t) s (w900349 s d t) m κ)) + 1) * w949398 (w500368 d (w807948 d t) s (w900349 s d t) m κ))) := by
  obtain ⟨k, hk⟩ : ∃ k, k = w500368 d (w807948 d t) s (w900349 s d t) m κ := ⟨_, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := w875755 s (w900349 s d t) m κ hd (w619629 d t)
  rw [← hk] at h1 h2 h3 h4 ⊢
  have hs := hO.1 k
  have w058584 : k ≤ w949398 k := le_trans (by nlinarith) hs
  obtain ⟨𝒯, hT, h⟩ := hC (v574918 (w807948 d t) × Fin d) (Fin 7 × Fin d) Unit (m + 1) (d + 1) (w949398 k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
    (by rw [Fintype.card_unit]; omega) (Nat.succ_pos m) (h4.trans w058584) (h3.trans w058584)
  refine ⟨𝒯, hT, fun J₀ Q hH => hG cF hF hA s m κ d t _ _ hd hc ?_⟩
  rw [← hk]
  exact hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos m) h4 h3 (h J₀ Q hH)

theorem w293640 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ w351061.w647290 x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem w622566 (ε A : ℝ) : w351061.w588642 0 ε A := fun F _ _ h => absurd h Module.finrank_pos.ne'

theorem w800575 {d : ℕ} {ε ε' A : ℝ} (hε : ε ≤ ε') (h : w351061.w588642 d ε A) : w351061.w588642 d ε' A := by
  intro F _ _ hF x h0 h1
  have h2 := h F hF x h0 h1
  have h3 := mul_le_mul_of_nonneg_right hε (w293640 x)
  linarith

theorem w019570 (hM : v700657) (𝒯 : List w673368) (h : ∀ T ∈ 𝒯, T.v855993) : ∃ J₀ Q, ∀ T ∈ 𝒯, T.w165908 J₀ Q := by
  induction 𝒯 with
  | nil => exact ⟨0, 0, by simp⟩
  | cons T l ih =>
    obtain ⟨J, Q, hl⟩ := ih fun T hT => h T (List.mem_cons_of_mem _ hT)
    obtain ⟨J', Q', hT⟩ := hM T (h T List.mem_cons_self)
    refine ⟨max J J', max Q Q', List.forall_mem_cons.2 ⟨hT.mono (le_max_right _ _) (le_max_right _ _), fun T' hT' => ?_⟩⟩
    exact (hl T' hT').mono (le_max_left _ _) (le_max_left _ _)

theorem w332822 {w468242 w949398 : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (hM : v700657) (hC : w574104 w468242) (hO : w872128 w949398)
    (hF : w797187 cF) (hA : w292731) (hG : w198344) : w351061.v419420 := by
  intro ε hε d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, w622566 _ _⟩
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  obtain ⟨s, hs⟩ := w319605
  obtain ⟨m, κ, hc⟩ := hs (w900349 s d t)
  obtain ⟨𝒯, hT, h⟩ := w209850 hC hO hF hA hG hd hc
  obtain ⟨J₀, Q, hH⟩ := w019570 hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, w800575 ht.le (h J₀ Q hH)⟩

end w439130

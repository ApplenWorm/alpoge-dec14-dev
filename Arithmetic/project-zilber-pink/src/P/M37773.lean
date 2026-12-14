module
public import P.M77306
public import P.M71675
public import P.M24775
public import P.M79890
public import P.M71061

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.w865716
open w357961 w357961.w080701 w903466 w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c)

def w023968 (k : ℕ) : Option (Fin k ⊕ Fin (G.n - k)) → ℕ
  | none => k
  | some (.inl a) => a
  | some (.inr b) => k + 1 + b

def w504901 {g : w566519} {n : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ} (C : v887503 g n G.n τ₀ τ₁ ϑ) (k : ℕ) :
    Option (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => (C.S (G.n - G.w023968 k i.1) i.2).w321324

def w555287 (k : ℕ) (v : w131897 → 𝓞 L) : Option (Fin k ⊕ Fin (G.n - k)) → w131897 → 𝓞 L :=
  fun α => α.elim v fun β => G.w299127 k (G.w023968 k (some β))

def w431787 (c₀ : ℤ) (k : ℕ) (v : w131897 → 𝓞 L) : Option (Fin k ⊕ Fin (G.n - k)) → w131897 → 𝓞 L :=
  fun α => α.elim v fun β => G.w143513 c₀ k (G.w023968 k (some β))

theorem w811660 (hR : w883580.Field.v690086.w327258 L) : ∃ c : ℕ, ∀ (w : w883580.Field.v690086.w178017 L) (sc : w816080) (g : w566519) (p₀ : v921748 L)
    (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : w865716 (w.v072991 1) w.w809109)
    (C : v887503 g sc.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (G₀ e₀ ε₀ : ℝ),
    G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ → ∀ k < G.n,
    (∀ x x' : w.W.M.F, w.w937997 sc (G.w504901 C k) (G.w555287 k (w.w623945 1 (G.X k))) x →
      w.w937997 sc (G.w504901 C k) (G.w555287 k (G.w641148 k)) x' →
      dist ((w.v485645 p₀).v885041 (g.β.toNNReal • x')) ((w.v485645 p₀).v885041 (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
    ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
    ∀ x x' : w.W.M.F, w.w937997 sc (G.w504901 C k) (G.w431787 c' k (w.w623945 1 (G.X k))) x →
      w.w937997 sc (G.w504901 C k) (G.w431787 c' k (G.small (G.w603930 c') k)) x' →
      dist ((w.v485645 p₀).v885041 (g.β.toNNReal • x')) ((w.v485645 p₀).v885041 (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  classical
  obtain ⟨c₀, H⟩ := hR
  refine ⟨c₀, fun w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF k hk => ?_⟩
  obtain ⟨w271445, hj0⟩ : ∃ j : Fin (G.n - k), (j : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hr : G.n - 1 - k < G.n := by omega
  have w240417 : G.n - G.w023968 k none = G.n - 1 - k + 1 := by simp only [w023968]; omega
  have w683407 : G.n - G.w023968 k (some (.inr w271445)) = G.n - 1 - k := by simp only [w023968, hj0]; omega
  have hP : ((p₀.1.P : ℕ) : ℝ) = ((G.q₀ : ℕ) : ℝ) := by rw [hF.w003953]
  have w790002 : ((p₀.1.P : ℕ) : ℝ) ≤ sc.T := by rw [hP]; exact hF.w993878
  have hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (Fin k ⊕ Fin (G.n - k))) ≤ sc.T := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show k + (G.n - k) + 1 = G.n + 1 by omega]
    have h := hF.card_le
    have hd : (0 : ℝ) ≤ Fintype.card w.D := by positivity
    push_cast
    nlinarith
  have hw1 : ∀ i, C.l (G.n - 1 - k) ≤ i → i < C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) →
      (C.S (G.n - G.w023968 k none) (w974472 G.n τ₀ τ₁ (G.n - 1 - k))).f i =
        (C.S (G.n - G.w023968 k (some (.inr w271445))) (w974472 G.n τ₀ τ₁ (G.n - 1 - k))).f i + 1 := by
    intro i h1 h2
    rw [w240417, w683407, C.w239707 _ hr i, if_pos ⟨h1, h2⟩]
  have w503105 : ∀ i, (i < C.l (G.n - 1 - k) ∨ C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) ≤ i) →
      (C.S (G.n - G.w023968 k none) (w974472 G.n τ₀ τ₁ (G.n - 1 - k))).f i =
        (C.S (G.n - G.w023968 k (some (.inr w271445))) (w974472 G.n τ₀ τ₁ (G.n - 1 - k))).f i := by
    intro i h
    rw [w240417, w683407, C.w239707 _ hr i, if_neg (by omega), add_zero]
  have w054873 : Real.exp ((C.Lw (G.n - 1 - k) : ℝ) * g.η) ≤ ((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    rw [hP]; exact C.w599225 _ hr
  have w222182 : ∀ τ', τ' ≠ w974472 G.n τ₀ τ₁ (G.n - 1 - k) → ∀ i,
      (C.S (G.n - G.w023968 k none) τ').f i = (C.S (G.n - G.w023968 k (some (.inr w271445))) τ').f i := by
    intro τ' hτ' i
    rw [w240417, w683407, C.w875135 _ hr τ' hτ']
  have w886568 : p₀.1.ι (w974472 G.n τ₀ τ₁ (G.n - 1 - k) • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
  have w966046 : ∀ Y : w131897 → 𝓞 L, v780494 (fun o => w.w623945 1 (G.X k) o ≠ w.w623945 1 (G.X k) o + (0 : 𝓞 L) * Y o) ≤
      sc.τ / 4 := by
    intro Y
    rw [w063112.w030168 fun o h => h (by simp)]
    linarith [sc.w282656]
  have w125642 : Loc (w.w623945 1 (G.X k)) :=
    (w667124.w044136 G hk).1.comp (fun t => w136914 (w.v072991 1) t.1)
  have w075152 := w667124.w044136 G hk
  have w867660 : p₀.1.ι (w974472 G.n τ₀ τ₁ (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L)) = 0 := by
    have h1 : w974472 G.n τ₀ τ₁ (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L) = ((G.s : ℕ) : 𝓞 L) :=
      map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) (w974472 G.n τ₀ τ₁ (G.n - 1 - k))) G.s
    rw [h1, map_natCast, CharP.cast_eq_zero_iff (w637941 p₀.1.P) (p₀.1.P : ℕ), hF.w003953]
    exact dvd_pow_self _ (by have := G.w473216; omega)
  refine ⟨fun x x' hx hx' => ?_, fun c' hc' x x' hx hx' => ?_⟩
  · have w313102 : ∀ v : w131897 → 𝓞 L, G.w555287 k v = fun α => α.elim v fun γ => w.w623945 1 (w667124.w038799 G k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (w667124.w935623 G hk (.inl a)).symm
      · exact (w667124.w935623 G hk (.inr j)).symm
    have w664436 : Loc (G.w641148 k) := by
      rw [← G.w058114 hk.le]
      exact (G.w792467 hk.le).1.comp (w136914 (w.v072991 1))
    have w581657 : v780494 (fun o => G.w641148 k o ≠ w.w623945 1 (G.X k) o +
        ((G.s : ℕ) : 𝓞 L) * w.w623945 1 (w667124.w038799 G k (.inr w271445)) o) ≤ sc.τ / 4 := by
      have e : w.w623945 1 (w667124.w038799 G k (.inr w271445)) = G.w641148 (k + 1) := by
        show (fun ω => w136914 (w.v072991 1) (w667124.w038799 G k (.inr w271445) ω)) = _
        rw [w667124.w935623 G hk]
        simp only [w667124.v498322, Sum.elim_inr, hj0, add_zero, w865716.w299127]
        rw [if_neg (by omega)]
      rw [e]
      exact (G.w622658 hk).trans (w667124.w076544 hF)
    rw [w313102] at hx hx'
    rw [dist_comm]
    exact H w sc g hF.w654594 p₀ w790002 (Fin k) (Fin (G.n - k)) w271445 hcard (w974472 G.n τ₀ τ₁ (G.n - 1 - k))
      (fun i => C.S (G.n - G.w023968 k i.1) i.2) (fun _ _ => C.w514851 _ _ _) (fun _ _ => C.w079639 _ _ _)
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 w503105 w054873 w222182
      (G.w990750 k) (w667124.w502714 G k) (w667124.w884313 G k) (G.X k) (w667124.low G k) (w667124.high G k)
      (w667124.w419514 hF k) (w667124.w552839 hF k) w075152
      (w667124.w456020 G k) (w667124.w038799 G k) (w667124.w773167 G hk) (w667124.w485774 G hk)
      (w667124.w772145 G hk) (fun γ => ⟨w667124.w861353 hF hk γ, w667124.w773815 hF hk γ⟩)
      (fun P hP => w667124.w938803 hF hk hP) (w667124.w981308 hF hk w271445 hj0) (w667124.w608596 hF k)
      0 ((G.s : ℕ) : 𝓞 L) w886568 w867660 (w667124.w104963 hF) (w667124.w301718 hF hk)
      (w.w623945 1 (G.X k)) (G.w641148 k) w125642 w664436 (w966046 _) w581657 x x' hx hx'
  · have vS : ∀ v : w131897 → 𝓞 L, G.w431787 c' k v =
        fun α => α.elim v fun γ => w.w623945 1 (w667124.w947571 G c' k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (w667124.w920887 G hc' hk (.inl a)).symm
      · exact (w667124.w920887 G hc' hk (.inr j)).symm
    have w791543 : Loc (G.small (G.w603930 c') k) := by
      rw [← G.w554645 hc' hk]
      exact (G.w125368 hc' hk).1.comp (w136914 (w.v072991 1))
    have w953960 : p₀.1.ι (w974472 G.n τ₀ τ₁ (G.n - 1 - k) •
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L))) = 0 := by
      split_ifs
      · exact hF.w727326 k hk
      · rw [smul_mul', map_mul, hF.w727326 k hk, zero_mul]
    have w590464 : v780494 (fun o => G.small (G.w603930 c') k o ≠ w.w623945 1 (G.X k) o +
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) * w.w623945 1 (w667124.w947571 G c' k (.inr w271445)) o) ≤
        sc.τ / 4 := by
      have e : w.w623945 1 (w667124.w947571 G c' k (.inr w271445)) = G.w143513 c' k (k + 1) := by
        show (fun ω => w136914 (w.v072991 1) (w667124.w947571 G c' k (.inr w271445) ω)) = _
        rw [w667124.w920887 G hc' hk]
        simp only [w667124.v498322, Sum.elim_inr, hj0, add_zero]
      rw [e]
      refine le_trans (v724198.w344807 fun o h => ?_) ((G.w518655 hc' hk).trans (w667124.w740550 hF))
      by_cases h1 : k + 1 < G.n
      · simp only [w865716.w143513, if_neg (show ¬ k + 1 < k by omega), if_neg (show k + 1 ≠ G.n by omega),
          if_pos h1] at h
        exact h
      · have h2 : k + 1 = G.n := by omega
        simp only [w865716.w143513,  if_neg (show ¬ k + 1 < k by omega), if_pos h2, if_neg h1] at h
        have e2 : G.small (G.w603930 c') (k + 1) o = (c' : 𝓞 L) * w136914 (w.v072991 1) (G.R o) := by
          simp only [w865716.small, show G.n - (k + 1) = 0 by omega, w865716.w698976, w865716.w603930]
        rw [e2]
        intro h'
        apply h
        rw [h']
        ring
    rw [vS] at hx hx'
    rw [dist_comm]
    exact H w sc g hF.w654594 p₀ w790002 (Fin k) (Fin (G.n - k)) w271445 hcard (w974472 G.n τ₀ τ₁ (G.n - 1 - k))
      (fun i => C.S (G.n - G.w023968 k i.1) i.2) (fun _ _ => C.w514851 _ _ _) (fun _ _ => C.w079639 _ _ _)
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 w503105 w054873 w222182
      (G.w990750 k) (w667124.w502714 G k) (w667124.w884313 G k) (G.X k) (w667124.low G k) (w667124.high G k)
      (w667124.w419514 hF k) (w667124.w552839 hF k) w075152
      (w667124.w786284 G k) (w667124.w947571 G c' k) (w667124.w191441 G hc' hk) (w667124.w999977 G c' hk)
      (w667124.w449903 G c' hk)
      (fun γ => ⟨w667124.w957744 hF hk γ, w667124.w319517 hF hk γ⟩)
      (fun P hP => w667124.w747540 hF hc' hk hP) (w667124.w497764 hF hk w271445 hj0) (w667124.w608596 hF k)
      0 (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) w886568 w953960 (w667124.w104963 hF)
      (w667124.w510829 hF hk hc')
      (w.w623945 1 (G.X k)) (G.small (G.w603930 c') k) w125642 w791543 (w966046 _) w590464 x x' hx hx'

end w883580.Field.w865716

module
public import P.M67883

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w057328
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w514553 (sc : w816080) : 1 ≤ sc.Y := by
  obtain ⟨P, w572634⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.w654244
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.w899016 P w572634
  have hle := (sc.w694196 P w572634).2
  have : ((P : ℕ) : ℝ) ≤ sc.Y := hle
  linarith

open Classical in
theorem w287692 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) (s : κ → v921748 L → ℝ),
      w572497 w c sc g σ iA w563421 S q X V Ps s →
    ∀ γ : w820567 κ Ps sc.n, w115894 (Ps := Ps) g sc.T sc.n q γ ≠ 0 := by
  refine ⟨16, ?_⟩
  intro c hc w sc g σ κ _ _ iA w563421 S q _ J Θ _ _ _ X V Ps s hH γ
  rcases γ with α | ⟨⟨p, hp⟩, α, j⟩
  · exact NeZero.ne (q α)
  show w459440 (w147085 p) (w685664 g sc.T) sc.n (q α) (j.1 + 1) ≠ 0
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w874779 : sc.T ^ c ≤ g.β := hH.w654594.1.2.2.2.1
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith)).trans w874779
  have w438916 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hβ
  have w813904 : 1 < g.β * sc.T := by linarith
  have hx : 1 < w685664 g sc.T := one_lt_pow₀ w813904 (by norm_num)
  have hP2 : 2 ≤ w147085 p := p.1.P.2.two_le
  have hD : 1 ≤ Fintype.card w.D := by
    haveI : Nonempty w.D := w.ω.index_nonempty
    exact Fintype.card_pos
  have w790002 : ((w147085 p : ℕ) : ℝ) ≤ sc.T := by
    have h1 := (hH.w473136 p hp).2.2.1
    have hP1 : (1 : ℝ) ≤ ((w147085 p : ℕ) : ℝ) := by
      have : (1 : ℕ) ≤ w147085 p := by omega
      exact_mod_cast this
    exact (le_self_pow₀ hP1 (by omega)).trans h1
  obtain ⟨w236920, w502503, -⟩ := w933451 hP2 hx
  have w032021 : (1 : ℝ) ≤ (w263051 (w147085 p) (w685664 g sc.T) : ℝ) := by linarith
  have w931210 : (w263051 (w147085 p) (w685664 g sc.T) : ℝ) ≤ (g.β * sc.T) ^ 4 := by
    have h3 : (0 : ℝ) ≤ w685664 g sc.T := by linarith
    have h5 : ((w147085 p : ℕ) : ℝ) * w685664 g sc.T ≤ (g.β * sc.T) * (g.β * sc.T) ^ 3 :=
      mul_le_mul (w790002.trans w438916) le_rfl h3 (by linarith)
    have h4 : (g.β * sc.T) * (g.β * sc.T) ^ 3 = (g.β * sc.T) ^ 4 := by ring
    linarith
  have hj : j.1 ≤ 2 * sc.n := Nat.lt_succ_iff.mp j.2
  have hle : w202426 (w147085 p) (w685664 g sc.T) sc.n * w263051 (w147085 p) (w685664 g sc.T) ^ (j.1 + 1) ≤ q α := by
    have hR : ((w202426 (w147085 p) (w685664 g sc.T) sc.n * w263051 (w147085 p) (w685664 g sc.T) ^ (j.1 + 1) : ℕ) : ℝ) ≤
        (q α : ℝ) := by
      have e1 : ((w202426 (w147085 p) (w685664 g sc.T) sc.n * w263051 (w147085 p) (w685664 g sc.T) ^ (j.1 + 1) : ℕ) : ℝ) =
          (w263051 (w147085 p) (w685664 g sc.T) : ℝ) ^ (sc.n + 3 + (j.1 + 1)) := by
        unfold w202426; push_cast; ring
      rw [e1]
      have s1 : (w263051 (w147085 p) (w685664 g sc.T) : ℝ) ^ (sc.n + 3 + (j.1 + 1)) ≤
          (w263051 (w147085 p) (w685664 g sc.T) : ℝ) ^ (3 * sc.n + 4) := pow_le_pow_right₀ w032021 (by omega)
      have s2 : (w263051 (w147085 p) (w685664 g sc.T) : ℝ) ^ (3 * sc.n + 4) ≤ ((g.β * sc.T) ^ 4) ^ (3 * sc.n + 4) :=
        pow_le_pow_left₀ (by linarith) w931210 _
      have w624511 : ((g.β * sc.T) ^ 4) ^ (3 * sc.n + 4) ≤ (g.β * sc.T) ^ (c * (sc.n + 1)) := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ w813904.le (by nlinarith)
      have w886459 : (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ (w514553 sc))
      exact s1.trans (s2.trans (w624511.trans (w886459.trans (hH.side α))))
    exact_mod_cast hR
  exact (w287337 hP2 hx sc.n (q α) (j.1 + 1) hle).2.ne'

open Classical in
theorem w049136 (w : w178017 L) (g : w566519) (T : ℝ) (n : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (Ps : Finset (v921748 L)) (q : κ → ℕ) [∀ α, NeZero (q α)]
    [∀ γ : w820567 κ Ps n, NeZero (w115894 (Ps := Ps) g T n q γ)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, DecidableEq (Θ α)] (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α)
    (w090455 : w369767 (fun o α => (X α o, V α o))) :
    ∃ (w223361 : Type) (_ : Fintype w223361) (_ : DecidableEq w223361) (Z : w131897 → w223361)
      (w117843 : ∀ γ : w820567 κ Ps n, w131897 → w778835 w.D (w115894 (Ps := Ps) g T n q γ)),
      w369767 (fun o => ((fun α => (X α o, V α o)), Z o)) ∧ (∀ α, w117843 (Sum.inl α) = X α) ∧
      (∀ x, ∃ f : w223361 → w778835 w.D (w115894 (Ps := Ps) g T n q (Sum.inr x)), ∀ o, w117843 (Sum.inr x) o = f (Z o)) ∧
      w369767 (fun o => ((fun γ => w117843 γ o), (fun α => V α o))) := by
  haveI w713276 : Nonempty (∀ x : Ps × κ × Fin (2 * n + 1), w778835 w.D (w115894 (Ps := Ps) g T n q (Sum.inr x))) :=
    ⟨fun _ _ => 0⟩
  obtain ⟨Z, w512847, hind⟩ :=
    w264918 (∀ x : Ps × κ × Fin (2 * n + 1), w778835 w.D (w115894 (Ps := Ps) g T n q (Sum.inr x))) w090455.1
  have w286148 : w369767 (v908891 (fun o α => (X α o, V α o)) Z) := w250976.mpr ⟨w090455, w512847, hind.symm⟩
  let w117843 : ∀ γ : w820567 κ Ps n, w131897 → w778835 w.D (w115894 (Ps := Ps) g T n q γ) := fun γ =>
    Sum.rec (motive := fun γ => w131897 → w778835 w.D (w115894 (Ps := Ps) g T n q γ)) (fun α => X α)
      (fun x o => Z o x) γ
  let e : ((∀ α, w778835 w.D (q α) × Θ α) ×
      (∀ x : Ps × κ × Fin (2 * n + 1), w778835 w.D (w115894 (Ps := Ps) g T n q (Sum.inr x)))) ≃
      ((∀ γ : w820567 κ Ps n, w778835 w.D (w115894 (Ps := Ps) g T n q γ)) × (∀ α, Θ α)) :=
    { toFun := fun r => (fun γ => Sum.rec (motive := fun γ => w778835 w.D (w115894 (Ps := Ps) g T n q γ))
          (fun α => (r.1 α).1) (fun x => r.2 x) γ, fun α => (r.1 α).2)
      invFun := fun r => (fun α => (r.1 (Sum.inl α), r.2 α), fun x => r.1 (Sum.inr x))
      left_inv := fun r => rfl
      right_inv := fun r => by
        refine Prod.ext ?_ rfl
        funext γ
        rcases γ with α | x <;> rfl }
  refine ⟨_, inferInstance, inferInstance, Z, w117843, w286148, fun α => rfl, fun x => ⟨fun z => z x, fun o => rfl⟩, ?_⟩
  have hu := w063112.w523873 w286148 e
  have w990265 : (fun o => ((fun γ => w117843 γ o), (fun α => V α o))) =
      fun o => e (v908891 (fun o α => (X α o, V α o)) Z o) := by
    funext o
    refine Prod.ext ?_ rfl
    funext γ
    rcases γ with α | x <;> rfl
  rw [w990265]
  convert hu using 1

end w883580.Field.v690086.w993584.w057328

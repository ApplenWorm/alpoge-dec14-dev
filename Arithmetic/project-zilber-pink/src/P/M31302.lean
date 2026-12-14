module

public import P.M77489
public import P.M03961

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace w357961.v174784.v921000
open Flat (w844658)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}
  {A : Type} [Fintype A] [DecidableEq A] {k : A → v297605} {q : A} {ϖ L : ℝ}

structure w225498 (k : A → v297605) (q : A) (ϖ : ℝ) : Prop where
  box : ∀ a, -ϖ ≤ k a 0 ∧ k a 0 ≤ 0 ∧ 0 ≤ k a 1
  left : ∃ a, k a 0 = -ϖ
  right : k q 0 = 0

theorem w225498.v479103 (h : w225498 k q ϖ) : 0 ≤ ϖ := by
  obtain ⟨a, -⟩ := h.left
  linarith [(h.box a).1, (h.box a).2.1]

private def hat (k : A → v297605) (ϖ : ℝ) : A ⊕ Fin 2 → v297605 := Sum.elim k ![!₂[-ϖ, 0], 0]

private theorem w740529 (h : w225498 k q ϖ) : w844658 (hat k ϖ) - w844658 k = ϖ / 2 - w292643 k := by
  have hc := w602095 k (a := -ϖ) (a' := 0) (d := 0)
    (fun i => by simpa using h.box i) h.left ⟨q, h.right⟩
  have e : (![!₂[-ϖ, -0], !₂[0, -0]] : Fin 2 → v297605) = ![!₂[-ϖ, 0], 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [e] at hc
  rw [hat, hc, ← w762423]; ring

private def v485645 (ξ : E → ℝ) (L : ℝ) (k : A → v297605) (ϖ : ℝ) (p : (Bool ⊕ E) × (A ⊕ Fin 2)) : v297605 :=
  w892039 ξ L p.1 + hat k ϖ p.2

private def w158275 (q : A) : Bool ⊕ E → (Bool ⊕ E) × (A ⊕ Fin 2)
  | .inl true => (.inl true, .inl q)
  | v => (v, .inr 1)

private theorem w463437 (v : Bool ⊕ E) : (w158275 q v).1 = v := by
  rcases v with ((_ | _) | _) <;> rfl

private theorem w384731 (h : w225498 k q ϖ) (v : Bool ⊕ E) :
    v485645 ξ L k ϖ (w158275 q v) = w892039 ξ (L + k q 1) v := by
  rcases v with ((_ | _) | e) <;> ext i <;> fin_cases i <;>
    simp [v485645, w158275, hat, w892039, h.right, add_comm]

private theorem w344613 : v485645 ξ L k ϖ (.inl false, .inr 0) = !₂[-ϖ, 0] := by
  simp [v485645, hat, w892039]

private theorem w191423 (h : w462933 T ξ Y Γ ρ) (G : Flat) (hk : w225498 k q ϖ) :
    w255801 G (v493246 T) (v485645 ξ L k ϖ) (w767405 (w803705 T) {.inl true}ᶜ (w803705 T (.inl false))) ≤
      G.val (w156992 (w598649 T A) fun p => w892039 ξ L p.1 + k p.2) +
        (ϖ / 2 - w292643 k) * w539481 T (.inl false) := by
  haveI : Nonempty A := ⟨q⟩
  haveI := w801007 h.ne
  letI := w398169 h
  have hs := w913828 G (v493246 T) (w892039 ξ L) (hat k ϖ) (B := {.inl true}ᶜ)
    (w699225 h) (fun v _ => w967187 h v) (Sum.elim (fun _ => -1) ξ) (by
      rintro (b | e) w573381 (b' | e') hv' hle
      · obtain rfl : b = false := by simpa using w573381
        obtain rfl : b' = false := by simpa using hv'
        exact le_rfl
      · obtain rfl : b = false := by simpa using w573381
        exact w732984 h e'
      · linarith [(h.range e).1, show ξ e ≤ -1 from hle]
      · exact w291849 h hle) (u := .inl false) (by simp)
  rw [show hat k ϖ ∘ Sum.inl = k from rfl, w740529 hk, ← w927832] at hs
  refine hs.trans (add_le_add ?_ le_rfl)
  rw [w901070]
  refine w820066 G _ fun ⟨v, i⟩ => ?_
  rcases i with a | i
  · exact Or.inr ⟨(v, a), rfl, le_rfl⟩
  · left; simp [w767405]

private theorem w875425 (hξ : ∀ e, 0 ≤ ξ e) (hk : w225498 k q ϖ) (hL : 0 ≤ L) :
    ϖ / 2 ≤ w907786 (v485645 ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (w158275 q)) -
      w907786 (v485645 ξ L k ϖ) (univ.image (w158275 q)) := by
  have hH : 0 ≤ L + k q 1 := by linarith [(hk.box q).2.2]
  have he := w361229 (w892039 ξ (L + k q 1)) (u := .inl false) (v := .inl true) rfl rfl
    (by rintro ((_ | _) | e) <;> simp [w892039, hξ, hH]) !₂[-ϖ, 0] (by simp [hk.v479103, hH])
  rw [w673919 hH, abs_neg, abs_of_nonneg hk.v479103, neg_sq] at he
  have h3 : L + k q 1 ≤ √((L + k q 1) ^ 2 + ϖ ^ 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
  refine le_trans (by linarith) (sub_le_sub
    (w549803 (y' := fun o : Option (Bool ⊕ E) => o.elim !₂[-ϖ, 0] (w892039 ξ (L + k q 1))) fun
      | none => ⟨_, by simp, w344613⟩
      | some v => ⟨w158275 q v, by simp, w384731 hk v⟩)
    (w500815 (y' := w892039 ξ (L + k q 1)) fun p hp => ?_))
  obtain ⟨v, -, rfl⟩ := mem_image.1 hp
  exact subset_convexHull ℝ _ ⟨v, (w384731 hk v).symm⟩

private theorem w155871 (hξ : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y) (hY : 0 ≤ Y) (hk : w225498 k q ϖ) (hL : 0 < L) :
    w528716 k - k q 1 - w844658 k * (Y / L) ^ 2 - w844658 k * (ϖ / L) ≤
      w907786 (v485645 ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
              ({(.inl false, .inr 0)} ∪ univ.image (w158275 q))) -
        w907786 (v485645 ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (w158275 q)) := by
  haveI : Nonempty A := ⟨q⟩
  have hϖ := hk.v479103
  have hV := w680041 k
  have hq := (hk.box q).2.2
  have hH : 0 < L + k q 1 := by linarith
  obtain ⟨base, hbase⟩ : ∃ b : Bool ⊕ E → v297605,
      b = Function.update (w892039 ξ (L + k q 1)) (.inl true) !₂[-ϖ, 0] := ⟨_, rfl⟩
  have ht := w150638 base (fun a => k a + -k q) (δ := w844658 k) hH hϖ hY (by
      rintro ((_ | _) | e) <;> simp [hbase, w892039, hϖ, hY]
      · linarith
      · constructor <;> linarith [hξ e]) ⟨q, add_neg_cancel _⟩ fun a =>
    ⟨by simp [(hk.box a).2.1, hk.right], by
      rw [← sub_eq_add_neg, ← dist_eq_norm, w661398]
      exact w976448 (Set.finite_range k).isBounded ⟨a, rfl⟩ ⟨q, rfl⟩⟩
  have g1 : w844658 k * (Y / (L + k q 1)) ^ 2 ≤ w844658 k * (Y / L) ^ 2 := by gcongr; linarith
  have g2 : w844658 k * (ϖ / (L + k q 1)) ≤ w844658 k * (ϖ / L) := by gcongr; linarith
  rw [w787887 k (-k q), PiLp.neg_apply] at ht
  refine le_trans (by linarith) (sub_le_sub
    (w549803 (y' := Sum.elim base fun i => !₂[0, L + k q 1] + (k i + -k q)) fun i => ?_)
    (w500815 (y' := fun o : Option (Bool ⊕ E) => o.elim !₂[0, L + k q 1] base) fun p hp =>
      subset_convexHull ℝ _ ?_))
  · rcases i with ((_ | _) | e) | a
    · exact ⟨w158275 q (.inl false), by simp, by simp [w384731 hk, hbase]⟩
    · exact ⟨(.inl false, .inr 0), by simp, by simp [w344613, hbase]⟩
    · exact ⟨w158275 q (.inr e), by simp, by simp [w384731 hk, hbase]⟩
    · refine ⟨(.inl true, .inl a), by simp, ?_⟩
      ext i; fin_cases i <;> simp [v485645, hat, w892039, hk.right] <;> ring
  · rcases mem_union.1 hp with hp | hp
    · rw [mem_singleton.1 hp, w344613]; exact ⟨some (.inl true), by simp [hbase]⟩
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
      rw [w384731 hk]
      rcases v with ((_ | _) | e)
      · exact ⟨some (.inl false), by simp [hbase]⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some (.inr e), by simp [hbase]⟩

private theorem w872744 (h : w462933 T ξ Y Γ ρ) (G : Flat) (hk : w225498 k q ϖ)
    (hL : 0 < L) :
    G.val (w156992 T (w892039 ξ (L + k q 1))) + ϖ / 2 * w539481 T (.inl false) +
        (w528716 k - k q 1 - w844658 k * (Y / L) ^ 2 - w844658 k * (ϖ / L)) * w539481 T (.inl true) ≤
      w255801 G (v493246 T) (v485645 ξ L k ϖ) (w767405 (w803705 T) {.inl true}ᶜ (w803705 T (.inl false))) := by
  haveI := w801007 h.ne
  letI := w398169 h
  obtain ⟨κ, hκ⟩ : ∃ κ : (Bool ⊕ E) × (A ⊕ Fin 2) → Setoid (w359708 T), κ = fun p =>
      if p ∈ univ.image (w158275 q) then w767405 (w803705 T) {.inl true}ᶜ (w803705 T (.inl false)) p else ⊤ :=
    ⟨_, rfl⟩
  have w739943 : ∀ v, κ (w158275 q v) = w803705 T v := fun v => by
    simp only [hκ]; rw [if_pos (mem_image_of_mem _ (mem_univ v))]
    rcases v with ((_ | _) | e) <;> simp [w767405, w158275, w732984 h]
  have w544534 : ∀ p ∉ univ.image (w158275 q), κ p = ⊤ := fun p hp => by simp only [hκ]; exact if_neg hp
  have hinv : ∀ p, w285412 Γ (κ p) := fun p => by
    by_cases hp : p ∈ univ.image (w158275 q)
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp; rw [w739943]; exact w699225 h v
    · rw [w544534 p hp]; exact w169290
  have hsep : ∀ x x', (∀ p, κ p x x') → x = x' := fun x x' hx => w438802 fun v => by
    have := hx (w158275 q v); rwa [w739943] at this
  have s0 : G.val (w156992 T (w892039 ξ (L + k q 1))) ≤ w255801 G (v493246 T) (v485645 ξ L k ϖ) κ := by
    rw [w814000]
    exact w820066 G _ fun v => Or.inr ⟨w158275 q v, w384731 hk v, (w739943 v).le⟩
  have s1 := w600275 G (v485645 ξ L k ϖ) (w924032 h) (w183610 h.ne) hinv hsep
    (w699225 h (.inl false)) (w967187 h (.inl false)) w544534 (u := w158275 q (.inl false))
    (mem_image_of_mem _ (mem_univ _)) (w739943 _).le {(.inl false, .inr 0)}
  have s2 := w600275 G (v485645 ξ L k ϖ) (w924032 h) (w183610 h.ne)
    (w285412.w860049 hinv (w699225 h (.inl false)) {(.inl false, .inr 0)})
    (fun x x' hx => hsep x x' fun p =>
      w944201 κ {(.inl false, .inr 0)} (w803705 T (.inl false)) p (hx p))
    (w699225 h (.inl true)) (w967187 h (.inl true))
    (S := {(.inl false, .inr 0)} ∪ univ.image (w158275 q))
    (fun p hp => by
      rw [w061417 _ _ fun h' => hp (mem_union_left _ h')]
      exact w544534 p fun h' => hp (mem_union_right _ h'))
    (u := w158275 q (.inl true)) (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
    (by rw [w061417 _ _ (by simp [w158275])]; exact (w739943 _).le)
    (univ.image fun a => (.inl true, .inl a))
  have c1 := w875425 (fun e => (h.range e).1) hk hL.le
  have c2 := w155871 h.range h.w625194 hk hL
  rw [← w927832] at s1 s2
  have m1 := mul_le_mul_of_nonneg_right c1 (w783136 T (.inl false))
  have w066881 := mul_le_mul_of_nonneg_right c2 (w783136 T (.inl true))
  refine le_trans (by linarith)
    (s2.trans (w852201 G _ _ fun p => w570566 (w570566 ?_ fun h' => ?_) fun h' => ?_))
  · simp only [hκ]; split_ifs; exacts [le_rfl, le_top]
  · rw [mem_singleton.1 h']; simp [w767405]
  · obtain ⟨a, -, rfl⟩ := mem_image.1 h'; exact le_rfl

theorem w091029 (h : w462933 T ξ Y Γ ρ) (G : Flat) (hk : w225498 k q ϖ) (hL : 0 < L) :
    G.val (w156992 T (w892039 ξ (L + k q 1))) + w292643 k * w539481 T (.inl false) +
        (w528716 k - k q 1 - w844658 k * (Y / L) ^ 2 - w844658 k * (ϖ / L)) * w539481 T (.inl true) ≤
      G.val (w156992 (w598649 T A) fun p => w892039 ξ L p.1 + k p.2) := by
  linarith [w191423 h G hk (L := L), w872744 h G hk hL]

end w357961.v174784.v921000

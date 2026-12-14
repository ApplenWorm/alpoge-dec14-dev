module

public import P.M77489
public import P.M03961

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace w357961.v174784.v921000
open Flat (w844658)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}
  {A : Type} [Fintype A] [DecidableEq A] {k : A → v297605} {q : A} {ϖ L : ℝ}

structure w225498 (k : A → v297605) (q : A) (ϖ : ℝ) : Prop where
  box : ∀ a, -ϖ ≤ k a 0 ∧ k a 0 ≤ 0 ∧ 0 ≤ k a 1
  left : ∃ a, k a 0 = -ϖ
  right : k q 0 = 0

theorem w225498.v479103 (h : w225498 k q ϖ) : 0 ≤ ϖ := by linarith [(h.box q).1, h.right]

private def hat (k : A → v297605) (ϖ : ℝ) : A ⊕ Fin 2 → v297605 := Sum.elim k ![!₂[-ϖ, 0], 0]

private theorem w740529 (h : w225498 k q ϖ) : w844658 (hat k ϖ) - w844658 k = ϖ / 2 - w292643 k := by
  have h1 := w602095 k (a := -ϖ) (a' := 0) (d := 0) (by simpa using h.box) h.left ⟨q, h.right⟩
  have h0 : (!₂[0, 0] : v297605) = 0 := by ext i; fin_cases i <;> rfl
  rw [neg_zero, h0] at h1
  rw [hat, h1, ← w762423]
  ring

private def v485645 (ξ : E → ℝ) (L : ℝ) (k : A → v297605) (ϖ : ℝ) (p : (Bool ⊕ E) × (A ⊕ Fin 2)) : v297605 :=
  w892039 ξ L p.1 + hat k ϖ p.2

private def w158275 (q : A) : Bool ⊕ E → (Bool ⊕ E) × (A ⊕ Fin 2)
  | .inl true => (.inl true, .inl q)
  | v => (v, .inr 1)

private theorem w463437 (v : Bool ⊕ E) : (w158275 q v).1 = v := by rcases v with (_ | _) | e <;> rfl

private theorem w384731 (h : w225498 k q ϖ) (v : Bool ⊕ E) :
    v485645 ξ L k ϖ (w158275 q v) = w892039 ξ (L + k q 1) v := by
  rcases v with (_ | _) | e
  · exact add_zero _
  · ext i
    fin_cases i <;> simp [v485645, w158275, hat, w892039, h.right]
  · exact add_zero _

private theorem w344613 : v485645 ξ L k ϖ (.inl false, .inr 0) = !₂[-ϖ, 0] := zero_add _

private theorem w191423 (h : w462933 T ξ Y Γ ρ) (G : Flat) (hk : w225498 k q ϖ) :
    w255801 G (v493246 T) (v485645 ξ L k ϖ) (w767405 (w803705 T) {.inl true}ᶜ (w803705 T (.inl false))) ≤
      G.val (w156992 (w598649 T A) fun p => w892039 ξ L p.1 + k p.2) + (ϖ / 2 - w292643 k) * w539481 T (.inl false) := by
  let := w398169 h
  have := w801007 h.ne
  have : Nonempty A := ⟨q⟩
  have chain := w913828 (Γ := Γ) G (v493246 T) (w892039 ξ L) (hat k ϖ) (B := {.inl true}ᶜ) (w699225 h)
    (fun v _ => w967187 h v) (Sum.elim (fun _ => -1) ξ) (u := .inl false) ?_ (by simp)
  · have start : w255801 G (v493246 T) (v485645 ξ L k ϖ) (w767405 (w803705 T) {.inl true}ᶜ ⊤) ≤
        w255801 G (v493246 T) (fun p : (Bool ⊕ E) × A => w892039 ξ L p.1 + k p.2) fun p => w803705 T p.1 := by
      refine w820066 G _ ?_
      rintro ⟨v, a | c⟩
      exacts [.inr ⟨(v, a), rfl, le_rfl⟩, .inl (by simp [w767405])]
    rw [w901070, ← w740529 hk, w927832]
    exact chain.trans (add_le_add_left start _)
  · rintro ((_ | _) | e) w573381 ((_ | _) | e') hv' hle
    any_goals exact absurd (mem_singleton_self _) (mem_compl.1 w573381)
    any_goals exact absurd (mem_singleton_self _) (mem_compl.1 hv')
    exacts [le_rfl, w732984 h e', absurd ((h.range e).1.trans hle) (by norm_num), w291849 h hle]

private theorem w875425 (hξ : ∀ e, 0 ≤ ξ e) (hk : w225498 k q ϖ) (hL : 0 ≤ L) :
    ϖ / 2 ≤ w907786 (v485645 ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (w158275 q)) -
      w907786 (v485645 ξ L k ϖ) (univ.image (w158275 q)) := by
  have hH : 0 ≤ L + k q 1 := add_nonneg hL (hk.box q).2.2
  have edge := w361229 (w892039 ξ (L + k q 1)) (u := .inl false) (v := .inl true) rfl rfl
    (by rintro ((_ | _) | e) <;> simp [w892039, hH, hξ]) !₂[-ϖ, 0] (by simp [hH, hk.v479103])
  have h1 : w907786 (v485645 ξ L k ϖ) (univ.image (w158275 q)) ≤ w844658 (w892039 ξ (L + k q 1)) := w500815 fun p hp => by
    obtain ⟨v, -, rfl⟩ := mem_image.1 hp
    exact subset_convexHull ℝ _ ⟨v, (w384731 hk v).symm⟩
  have h2 : w844658 (fun o : Option (Bool ⊕ E) => o.elim !₂[-ϖ, 0] (w892039 ξ (L + k q 1))) ≤
      w907786 (v485645 ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (w158275 q)) := w549803 fun o => by
    rcases o with _ | v
    exacts [⟨_, by simp, w344613⟩, ⟨w158275 q v, by simp, w384731 hk v⟩]
  have h3 : L + k q 1 ≤ √((L + k q 1) ^ 2 + (-ϖ) ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [w673919 hH, abs_neg, abs_of_nonneg hk.v479103] at edge
  linarith

private theorem w155871 (hξ : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y) (hY : 0 ≤ Y) (hk : w225498 k q ϖ) (hL : 0 < L) :
    w528716 k - k q 1 - w844658 k * (Y / L) ^ 2 - w844658 k * (ϖ / L) ≤
      w907786 (v485645 ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
              ({(.inl false, .inr 0)} ∪ univ.image (w158275 q))) -
        w907786 (v485645 ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (w158275 q)) := by
  have : Nonempty A := ⟨q⟩
  have w226872 : L ≤ L + k q 1 := le_add_of_nonneg_right (hk.box q).2.2
  let base : Bool ⊕ E → v297605 := Function.update (w892039 ξ (L + k q 1)) (.inl true) !₂[-ϖ, 0]
  have hϖ := hk.v479103
  have w474137 : ∀ e, -ϖ ≤ ξ e := fun e => (neg_nonpos.2 hϖ).trans (hξ e).1
  have top := w150638 base (fun a => k a + -k q) (δ := w844658 k) (hL.trans_le w226872) hϖ hY
    (by rintro ((_ | _) | e) <;> simp [base, w892039, hϖ, hY, hξ, w474137, (neg_nonpos.2 hϖ).trans hY])
    ⟨q, add_neg_cancel _⟩ fun a => ⟨by simpa [hk.right] using (hk.box a).2.1, by
      rw [← sub_eq_add_neg, ← dist_eq_norm, w661398]
      exact w976448 (Set.finite_range k).isBounded ⟨a, rfl⟩ ⟨q, rfl⟩⟩
  have h1 : w907786 (v485645 ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (w158275 q)) ≤
      w844658 fun o : Option (Bool ⊕ E) => o.elim !₂[0, L + k q 1] base := w500815 fun p hp => by
    refine subset_convexHull ℝ _ ?_
    rcases mem_union.1 hp with hp | hp
    · exact ⟨some (.inl true), by rw [mem_singleton.1 hp, w344613]; simp [base]⟩
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
      rw [w384731 hk]
      by_cases w573381 : v = .inl true
      exacts [⟨none, by rw [w573381]; rfl⟩, ⟨some v, Function.update_of_ne w573381 ..⟩]
  have h2 : w844658 (Sum.elim base fun a => !₂[0, L + k q 1] + (k a + -k q)) ≤
      w907786 (v485645 ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
        ({(.inl false, .inr 0)} ∪ univ.image (w158275 q))) := w549803 fun i => by
    rcases i with v | a
    · by_cases w573381 : v = .inl true
      · exact ⟨(.inl false, .inr 0), by simp, by rw [w344613, w573381]; simp [base]⟩
      · exact ⟨w158275 q v, by simp, (w384731 hk v).trans (Function.update_of_ne w573381 ..).symm⟩
    · refine ⟨(.inl true, .inl a), by simp, ?_⟩
      ext i
      fin_cases i <;> simp [v485645, hat, w892039, hk.right]
      ring
  have hV := w680041 k
  have hH := hL.trans_le w226872
  have e1 : w844658 k * (Y / (L + k q 1)) ^ 2 ≤ w844658 k * (Y / L) ^ 2 := by gcongr
  have e2 : w844658 k * (ϖ / (L + k q 1)) ≤ w844658 k * (ϖ / L) := by gcongr
  rw [w787887, PiLp.neg_apply] at top
  linarith

private theorem w872744 (h : w462933 T ξ Y Γ ρ) (G : Flat) (hk : w225498 k q ϖ) (hL : 0 < L) :
    G.val (w156992 T (w892039 ξ (L + k q 1))) + ϖ / 2 * w539481 T (.inl false) +
        (w528716 k - k q 1 - w844658 k * (Y / L) ^ 2 - w844658 k * (ϖ / L)) * w539481 T (.inl true) ≤
      w255801 G (v493246 T) (v485645 ξ L k ϖ) (w767405 (w803705 T) {.inl true}ᶜ (w803705 T (.inl false))) := by
  let := w398169 h
  let S : Finset ((Bool ⊕ E) × (A ⊕ Fin 2)) := univ.image (w158275 q)
  have hS : ∀ v, w158275 q v ∈ S := fun v => mem_image_of_mem _ (mem_univ v)
  let κ : (Bool ⊕ E) × (A ⊕ Fin 2) → Setoid (w359708 T) := fun p => if p ∈ S then w803705 T p.1 else ⊤
  have hκ : ∀ v, κ (w158275 q v) = w803705 T v := fun v => (ite_eq_left (hS v)).trans (by rw [w463437])
  have hinv : ∀ p, w285412 Γ (κ p) := fun p => by
    simp only [κ]
    split_ifs
    exacts [w699225 h _, w169290]
  have hsep : ∀ x x', (∀ p, κ p x x') → x = x' := fun x x' hx => w438802 fun v => hκ v ▸ hx (w158275 q v)
  have start : w255801 G (v493246 T) (w892039 ξ (L + k q 1)) (w803705 T) ≤ w255801 G (v493246 T) (v485645 ξ L k ϖ) κ :=
    w820066 G _ fun v => .inr ⟨w158275 q v, w384731 hk v, (hκ v).le⟩
  have corner := w600275 G (v485645 ξ L k ϖ) (w924032 h) (w183610 h.ne) hinv hsep
    (w699225 h (.inl false)) (w967187 h _) (S := S) (fun p hp => ite_eq_right hp) (hS _) (hκ _).le
    {(.inl false, .inr 0)}
  set κ' := w860049 κ {(.inl false, .inr 0)} (w803705 T (.inl false))
  have top := w600275 G (v485645 ξ L k ϖ) (κ := κ') (w924032 h) (w183610 h.ne)
    (w285412.w860049 hinv (w699225 h _) _) (fun x x' hx => hsep x x' fun p => w944201 κ _ _ p (hx p))
    (w699225 h (.inl true)) (w967187 h _) (S := {(.inl false, .inr 0)} ∪ S)
    (fun p hp => by
      rw [mem_union, not_or] at hp
      exact (w061417 κ _ hp.1).trans (ite_eq_right hp.2))
    (mem_union_right _ (hS _)) ((w944201 ..).trans (hκ _).le) (univ.image fun a => (.inl true, .inl a))
  have drop := w852201 G (v493246 T) (v485645 ξ L k ϖ) (κ := w767405 (w803705 T) {.inl true}ᶜ (w803705 T (.inl false)))
    (κ' := w860049 κ' (univ.image fun a => (.inl true, .inl a)) (w803705 T (.inl true))) fun p => by
      refine w570566 (w570566 ?_ fun hp => ?_) fun hp => ?_
      · by_cases hp : p ∈ S
        · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
          rw [hκ]
          rcases v with (_ | _) | e <;> simp [w767405, w158275, w732984 h]
        · exact le_top.trans (ite_eq_right hp).ge
      · simp [mem_singleton.1 hp, w767405]
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hp
        exact le_rfl
  rw [← w927832] at corner top
  rw [w814000]
  linarith [mul_le_mul_of_nonneg_right (w875425 (fun e => (h.range e).1) hk hL.le) (w783136 T (.inl false)),
    mul_le_mul_of_nonneg_right (w155871 h.range h.w625194 hk hL) (w783136 T (.inl true))]

theorem w091029 (h : w462933 T ξ Y Γ ρ) (G : Flat) (hk : w225498 k q ϖ) (hL : 0 < L) :
    G.val (w156992 T (w892039 ξ (L + k q 1))) + w292643 k * w539481 T (.inl false) +
        (w528716 k - k q 1 - w844658 k * (Y / L) ^ 2 - w844658 k * (ϖ / L)) * w539481 T (.inl true) ≤
      G.val (w156992 (w598649 T A) fun p => w892039 ξ L p.1 + k p.2) := by
  linarith [w191423 (L := L) h G hk, w872744 h G hk hL]

end w357961.v174784.v921000

module
public import P.M12343
public import P.M72641

@[expose] public section

namespace w357961.v810778.v335278
open Finset w933934 Classical
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
noncomputable section
attribute [local instance] Val.v509967

variable {ι X w613442 w881715 : Type} [Fintype X]

def w899098 (z : X) : ℕ := Fintype.equivFin X z
lemma w815024 : (w899098 : X → ℕ).Injective :=
  Fin.val_injective.comp (Fintype.equivFin X).injective
lemma w572574 (z : X) : w899098 z < card X :=
  (Fintype.equivFin X z).isLt

def w449639 (ρ : X → X) : X → Fin 3 → ℕ := Classical.epsilon fun a => ∀ y, w527648 (w899098 y) (a (ρ y)) (a y)

lemma w836875 (ρ : Equiv.Perm X) : (∀ y i, w449639 ρ y i < card X) ∧
    (∀ b : X → Fin 3 → ℕ, (∀ y, w527648 (w899098 y) (b (ρ y)) (b y)) ↔ b = w449639 ρ) ∧
    ∀ y z, w449639 ρ y 0 = w449639 ρ z 0 → ρ.SameCycle y z := by
  obtain ⟨a, -, hlt, hiff, huniq, -, -⟩ := v516095 ρ⁻¹ w899098 w815024 w572574
  have key : ∀ b : X → Fin 3 → ℕ, (∀ y, w527648 (w899098 y) (b (ρ y)) (b y)) ↔ b = a := by
    intro b
    rw [← hiff b]
    constructor
    · intro h y; simpa using h (ρ⁻¹ y)
    · intro h y; simpa using h (ρ y)
  have hl : w449639 ρ = a := (key _).1 (Classical.epsilon_spec (p := fun a => ∀ y, w527648 (w899098 y) (a (ρ y)) (a y))
    ⟨a, (key a).2 rfl⟩)
  subst hl
  have hL := (key (w449639 ρ)).2 rfl
  have w649264 : ∀ n y, w449639 ρ y 1 = n → ∃ s, ρ.SameCycle y s ∧ w449639 ρ s 1 = 0 ∧ w449639 ρ s 0 = w449639 ρ y 0 := by
    intro n
    induction n with
    | zero => exact fun y h => ⟨y, .refl _ _, h, rfl⟩
    | succ n ih =>
      intro y hy
      obtain ⟨h0, -, h2, h3⟩ := hL y
      by_cases e : w449639 ρ y 0 = w899098 y
      · have := (h2 e).1; omega
      obtain ⟨s, hs, hs1, hs0⟩ := ih (ρ y) (by have := (h3 e).1; omega)
      exact ⟨s, (Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)).trans hs, hs1, hs0.trans h0.symm⟩
  refine ⟨hlt, key, fun y z h => ?_⟩
  obtain ⟨s, hs, hs1, hs0⟩ := w649264 _ y rfl
  obtain ⟨t, ht, w038255, w846707⟩ := w649264 _ z rfl
  obtain rfl : s = t := huniq s t (by rw [hs0, w846707, h]) (by rw [hs1, w038255])
  exact hs.trans ht.symm

omit [Fintype X] in
lemma w347282 {μ σ : X → X} (hμ : μ.Involutive) (w955580 : ∀ z, μ z ≠ z) (w186996 : ∀ z, σ z ≠ z) (hσ : σ.Involutive)
    (n : ℕ) : ∀ z, (μ ∘ σ)^[n] z ≠ μ z := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun z h => w955580 z h.symm
  | one => exact fun z h => w186996 z (hμ.injective h)
  | more n ih _ =>
    intro z h
    rw [Function.iterate_succ', Function.iterate_succ] at h
    simp only [Function.comp_apply] at h
    have h' := congrArg σ (hμ.injective h)
    rw [hσ] at h'
    exact ih (μ (σ z)) (by rw [h', hμ])

def v992182 (μ σ : X → X) (z : X) : F := v777704 (w449639 (μ ∘ σ) z 0 < w449639 (μ ∘ σ) (μ z) 0)

lemma w853784 {μ σ : X → X} (hμ : μ.Involutive) (w955580 : ∀ z, μ z ≠ z) (hσ : σ.Involutive) (w186996 : ∀ z, σ z ≠ z)
    (z : X) : v992182 μ σ (μ z) = v992182 μ σ z + 1 ∧ v992182 μ σ (σ z) = v992182 μ σ z + 1 := by
  let ρ : Equiv.Perm X := (hσ.toPerm σ).trans (hμ.toPerm μ)
  obtain ⟨-, hiff, w890153⟩ := w836875 ρ
  have hL := (hiff (w449639 ρ)).2 rfl
  change (∀ y, w527648 (w899098 y) (w449639 (μ ∘ σ) (μ (σ y))) (w449639 (μ ∘ σ) y)) at hL
  have inv : ∀ y, w449639 (μ ∘ σ) (μ (σ y)) 0 = w449639 (μ ∘ σ) y 0 := fun y => (hL y).1.symm
  have w301269 : w449639 (μ ∘ σ) z 0 ≠ w449639 (μ ∘ σ) (μ z) 0 := fun h => by
    obtain ⟨k, -, hk⟩ := (w890153 z (μ z) h).exists_pow_eq'
    rw [Equiv.Perm.coe_pow] at hk
    exact w347282 hμ w955580 w186996 hσ k z hk
  have e1 : w449639 (μ ∘ σ) (σ z) 0 = w449639 (μ ∘ σ) (μ z) 0 := by rw [← inv (σ z), hσ]
  have e2 := inv z
  simp only [v992182, hμ z, e1, e2]
  rcases lt_or_gt_of_ne w301269 with h | h
  · rw [w147641 h, w689352 (lt_asymm h)]; exact ⟨by decide, by decide⟩
  · rw [w689352 (lt_asymm h), w147641 h]; exact ⟨by decide, by decide⟩

private lemma w513170 {κ : Type} [Nonempty κ] {w e : ℕ} (he : e < 2 ^ w) {a b : (κ → F) → Fin 3 → Fin w → F}
    {c : (κ → F) → F} (ha : ∀ j t, w843220 (a · j t)) (hb : ∀ j t, w843220 (b · j t)) (hc : w843220 c) :
    w646382 (311 * w + 52) fun y => v777704 ((c y = 1 ↔ w733006 (a y 0) < e) ∧ w733006 (a y 0) = w733006 (b y 0) ∧
      ((c y = 1 → w733006 (a y 1) = w733006 (b y 1) + 1 ∧ w733006 (b y 2) = w733006 (a y 2) + 1) ∧
        (¬ c y = 1 → w733006 (a y 0) = e ∧ w733006 (a y 1) = 0 ∧ w733006 (b y 2) = 0))) := by
  have lc : ∀ r : F, w843220 fun _ : κ → F => r := fun r => ⟨Classical.arbitrary κ, fun _ => r, fun _ => rfl⟩
  have w512847 : w733006 (w687516 w 0) = 0 := w042790 (by positivity)
  have w961853 : (0 : F).val = 0 := rfl
  have hv1 : (1 : F).val = 1 := rfl
  have w713276 : ¬ (0 : F) = 1 := by decide
  have add : ∀ (p q : (κ → F) → Fin w → F) (k : ℕ) (r : F), k < 2 ^ w → (∀ t, w843220 (p · t)) → (∀ t, w843220 (q · t)) →
      w646382 (6 * w + 1) fun y => v777704 (w733006 (p y) = w733006 (q y) + k + r.val) := fun p q k r hk hp hq =>
    w987486 (w195602 w (a := q) (b := fun _ => w687516 w k) (c := p) (ci := fun _ => r) hq (fun t => lc _) hp (lc r))
      fun y => by rw [w042790 hk]
  have cmp := w285766.w452360 w (a := (a · 0)) (b := fun _ => w687516 w e) (ci := fun _ => 0) (co := c) (ha 0)
    (fun t => lc _) (lc 0) hc
  have z := fun t => lc (w687516 w 0 t)
  have h3 := w782360 (add (a · 1) (b · 1) 0 1 (by positivity) (ha 1) (hb 1))
    (add (b · 2) (a · 2) 0 1 (by positivity) (hb 2) (ha 2))
  have h4 := w782360 (add (a · 0) (fun _ => w687516 w 0) e 0 he (ha 0) z)
    (w782360 (add (a · 1) (fun _ => w687516 w 0) 0 0 (by positivity) (ha 1) z)
      (add (b · 2) (fun _ => w687516 w 0) 0 0 (by positivity) (hb 2) z))
  have hif := w242364 hc h3 h4
  simp only [w591477] at hif
  have h0 := add (a · 0) (b · 0) 0 0 (by positivity) (ha 0) (hb 0)
  refine w550935 (w987486 (w782360 cmp (w782360 h0 hif)) fun y => w279204 ?_) (by omega)
  simp only [w042790 he, w512847, w961853, hv1, w713276, and_false, or_false, Nat.add_zero, Nat.zero_add]

lemma w189274 [Nonempty ι] {w e : ℕ} (he : e < 2 ^ w) {a b : (ι → F) → Fin 3 × Fin w → F} (ha : ∀ i, w843220 (a · i))
    (hb : ∀ i, w843220 (b · i)) : w646382 (400 * (w + 1)) fun x =>
      v777704 (w527648 e (fun i => w733006 fun t => b x (i, t)) fun i => w733006 fun t => a x (i, t)) := by
  have lit : ∀ {g : (ι → F) → F}, w843220 g → w843220 fun y : ι ⊕ Unit → F => g fun i => y (.inl i) := fun {g} hg => by
    obtain ⟨i, φ, h⟩ := hg; exact ⟨.inl i, φ, fun y => h _⟩
  have hc : w843220 fun y : ι ⊕ Unit → F => y (.inr ()) := ⟨.inr (), id, fun _ => rfl⟩
  refine w550935 (w243959 (w513170 he (a := fun y j t => a (fun i => y (.inl i)) (j, t))
    (b := fun y j t => b (fun i => y (.inl i)) (j, t)) (fun j t => lit (ha (j, t))) (fun j t => lit (hb (j, t))) hc)
    (fun x _ => v777704 (w733006 (fun t => a x (0, t)) < e)) fun x u => ?_) (by simp only [Fintype.card_unit]; omega)
  have hu : ∀ v : F, u = (fun _ => v) ↔ u () = v := fun v => ⟨fun h => h ▸ rfl, fun h => funext fun _ => h⟩
  simp only [Sum.elim_inl, Sum.elim_inr, w527648, hu]
  generalize w733006 (fun t => a x (0, t)) = w160042
  generalize w733006 (fun t => a x (1, t)) = A1
  generalize w733006 (fun t => a x (2, t)) = A2
  generalize w733006 (fun t => b x (0, t)) = w858269
  generalize w733006 (fun t => b x (1, t)) = w971503
  generalize w733006 (fun t => b x (2, t)) = w643057
  rcases w506225 (u ()) with h | h <;> by_cases hlt : w160042 < e <;> simp [h, hlt, v777704] <;> omega

private lemma w717412 {w : ℕ} (hX : card X < 2 ^ w) {μ σ : X → X} (hμ : μ.Involutive) (hσ : σ.Involutive)
    (o : X → F) (b : Fin 3 × X × Fin 3 × Fin w → F) :
    (((∀ z, (fun q : Fin 3 × Fin w => b (1, z, q.1, q.2)) = fun q => b (0, μ z, q.1, q.2)) ∧
        ∀ z, (fun q : Fin 3 × Fin w => b (2, z, q.1, q.2)) = fun q => b (1, σ z, q.1, q.2)) ∧
      ∀ j, w527648 (w899098 j) (fun i => w733006 fun t => b (2, j, i, t)) (fun i => w733006 fun t => b (0, j, i, t)) ∧
        (o j = 1 ↔ (w733006 fun t => b (0, j, 0, t)) < (w733006 fun t => b (1, j, 0, t)) ∨
          (w733006 fun t => b (0, j, 0, t)) = (w733006 fun t => b (1, j, 0, t)) ∧ (0 : F) = 1)) ↔
      (b = fun q => w687516 w (w449639 (μ ∘ σ) (![q.2.1, μ q.2.1, μ (σ q.2.1)] q.1) q.2.2.1) q.2.2.2) ∧
        ∀ z, o z = v992182 μ σ z := by
  obtain ⟨hlt, hiff, -⟩ := w836875 ((hσ.toPerm σ).trans (hμ.toPerm μ))
  change ∀ y i, w449639 (μ ∘ σ) y i < card X at hlt
  change ∀ c : X → Fin 3 → ℕ, (∀ y, w527648 (w899098 y) (c (μ (σ y))) (c y)) ↔ c = w449639 (μ ∘ σ) at hiff
  have w713276 : ¬ (0 : F) = 1 := by decide
  have hne' : ¬ (1 : F) = 0 := by decide
  have w573381 : ∀ y i, (w733006 fun t => w687516 w (w449639 (μ ∘ σ) y i) t) = w449639 (μ ∘ σ) y i :=
    fun y i => w042790 ((hlt y i).trans hX)
  have ho : ∀ z, (o z = 1 ↔ w449639 (μ ∘ σ) z 0 < w449639 (μ ∘ σ) (μ z) 0) ↔ o z = v992182 μ σ z := by
    intro z
    unfold v992182
    rcases w506225 (o z) with h | h <;> by_cases c : w449639 (μ ∘ σ) z 0 < w449639 (μ ∘ σ) (μ z) 0 <;> simp [h, c, v777704, w713276, hne']
  constructor
  · rintro ⟨⟨f1, f2⟩, w318654⟩
    have e1 : ∀ z i t, b (1, z, i, t) = b (0, μ z, i, t) := fun z i t => congrFun (f1 z) (i, t)
    have e2 : ∀ z i t, b (2, z, i, t) = b (0, μ (σ z), i, t) :=
      fun z i t => (congrFun (f2 z) (i, t)).trans (e1 _ _ _)
    have hN : (fun z i => w733006 fun t => b (0, z, i, t)) = w449639 (μ ∘ σ) :=
      (hiff _).1 fun y => by simpa only [e2] using (w318654 y).1
    have h0 : ∀ z i, (fun t => b (0, z, i, t)) = w687516 w (w449639 (μ ∘ σ) z i) :=
      fun z i => w348184 (congrFun (congrFun hN z) i)
    refine ⟨funext fun ⟨k, z, i, t⟩ => ?_, fun z => (ho z).1 ?_⟩
    · fin_cases k
      · exact congrFun (h0 z i) t
      · exact (e1 z i t).trans (congrFun (h0 _ i) t)
      · exact (e2 z i t).trans (congrFun (h0 _ i) t)
    · have := (w318654 z).2
      simp only [e1, congrFun (congrFun hN z) 0, congrFun (congrFun hN (μ z)) 0, w713276, and_false, or_false] at this
      exact this
  · rintro ⟨rfl, ho'⟩
    refine ⟨⟨fun z => rfl, fun z => rfl⟩, fun j => ⟨?_, ?_⟩⟩
    · show w527648 (w899098 j) (fun i => w733006 fun t => w687516 w (w449639 (μ ∘ σ) (μ (σ j)) i) t)
        (fun i => w733006 fun t => w687516 w (w449639 (μ ∘ σ) j i) t)
      simp only [w573381]
      exact (hiff _).2 rfl j
    · show o j = 1 ↔ (w733006 fun t => w687516 w (w449639 (μ ∘ σ) j 0) t) < (w733006 fun t => w687516 w (w449639 (μ ∘ σ) (μ j) 0) t) ∨
        (w733006 fun t => w687516 w (w449639 (μ ∘ σ) j 0) t) = (w733006 fun t => w687516 w (w449639 (μ ∘ σ) (μ j) 0) t) ∧ (0 : F) = 1
      simp only [w573381, w713276, and_false, or_false]
      exact (ho j).2 (ho' j)

lemma w118530 [Fintype w613442] [Fintype w881715] {w : ℕ} (hX : card X < 2 ^ w) {T : (ι → F) → X → w613442 → F}
    {S : (ι → F) → X → w881715 → F} {r r' o : (ι → F) → X → F} (hT : ∀ z k, w843220 (T · z k)) (hS : ∀ z k, w843220 (S · z k))
    (hr : ∀ z, w843220 (r · z)) (hr' : ∀ z, w843220 (r' · z)) (ho : ∀ z, w843220 (o · z)) (μ σ : (ι → F) → X → X) :
    v747052 (fun x => w427199 (T x) (r x) (μ x) ∧ w427199 (S x) (r' x) (σ x))
      (20000 * card X * (card w613442 + card w881715 + w + 1) * (w + 2) ^ 2) fun x => ∀ z, o x z = v992182 (μ x) (σ x) z := by
  rcases isEmpty_or_nonempty X with hXe | w876650
  · exact v747052.mono (v747052.v376620 (w624417 (s := 0) (p := fun z x => o x z = v992182 (μ x) (σ x) z) fun z => isEmptyElim z)
      fun _ _ => Iff.rfl) (by simp) (fun _ _ => trivial) fun _ _ => Iff.rfl
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | h
    · have := Fintype.card_pos (α := X); rw [pow_zero] at hX; omega
    · exact h
  have hB : Nonempty (ι ⊕ Fin 3 × X × Fin 3 × Fin w) := ⟨.inr (0, Classical.arbitrary X, 0, ⟨0, hw⟩)⟩
  have lit : ∀ {g : (ι → F) → F}, w843220 g → w843220 fun y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F => g fun i => y (.inl i) :=
    fun {g} hg => by obtain ⟨i, φ, h⟩ := hg; exact ⟨.inl i, φ, fun y => h _⟩
  have lb : ∀ q, w843220 fun y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F => y (.inr q) := fun q => ⟨.inr q, id, fun _ => rfl⟩
  have lc : ∀ c : F, w843220 fun _ : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F => c :=
    fun c => ⟨Classical.arbitrary _, fun _ => c, fun _ => rfl⟩
  have H1 := w440802 hX.le (T := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) => T fun i => y (.inl i)) (r := fun y => r fun i => y (.inl i))
    (v := fun y z (q : Fin 3 × Fin w) => y (.inr (0, z, q.1, q.2))) (o := fun y z q => y (.inr (1, z, q.1, q.2)))
    (fun z k => lit (hT z k)) (fun z => lit (hr z)) (fun _ _ => lb _) (fun _ _ => lb _) fun y => μ fun i => y (.inl i)
  have H2 := w440802 hX.le (T := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) => S fun i => y (.inl i)) (r := fun y => r' fun i => y (.inl i))
    (v := fun y z (q : Fin 3 × Fin w) => y (.inr (1, z, q.1, q.2))) (o := fun y z q => y (.inr (2, z, q.1, q.2)))
    (fun z k => lit (hS z k)) (fun z => lit (hr' z)) (fun _ _ => lb _) (fun _ _ => lb _) fun y => σ fun i => y (.inl i)
  have w478572 := w624417 fun z => w782360 (w189274 ((w572574 z).trans hX) (a := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) q => y (.inr (0, z, q.1, q.2)))
    (b := fun y q => y (.inr (2, z, q.1, q.2))) (fun _ => lb _) (fun _ => lb _))
    (w285766.w452360 w (a := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) t => y (.inr (0, z, 0, t))) (b := fun y t => y (.inr (1, z, 0, t)))
      (ci := fun _ => 0) (co := fun y => o (fun i => y (.inl i)) z) (fun _ => lb _) (fun _ => lb _) (lc 0) (lit (ho z)))
  have H := v747052.v873474 (P := fun y => w427199 (T fun i => y (.inl i)) (r fun i => y (.inl i)) (μ fun i => y (.inl i)) ∧
      w427199 (S fun i => y (.inl i)) (r' fun i => y (.inl i)) (σ fun i => y (.inl i)))
    (v747052.v873474 (v747052.mono H1 le_rfl (fun _ h => h.1) fun _ _ => Iff.rfl) (v747052.mono H2 le_rfl (fun _ h => h.1.2) fun _ _ => Iff.rfl))
    (v747052.v376620 w478572 fun _ _ => Iff.rfl)
  refine v747052.mono (v747052.elim H (fun x q => w687516 w (w449639 (μ x ∘ σ x) (![q.2.1, μ x q.2.1, μ x (σ x q.2.1)] q.1) q.2.2.1) q.2.2.2)
    ?_) ?_ (fun _ h => h) fun _ _ => Iff.rfl
  · intro x b hP
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact w717412 hX (fun z => hP.1.w236211 z) (fun z => hP.2.w236211 z) (o x) b
  · simp only [Fintype.card_prod, Fintype.card_fin]
    have h1 : 1 ≤ (w + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have key : card X * (414 * w + 401) ≤ card X * (w + 2) ^ 2 * (8000 * w + 12000) := by
      calc card X * (414 * w + 401) ≤ card X * 1 * (8000 * w + 12000) := by rw [mul_one]; gcongr <;> omega
        _ ≤ _ := by gcongr
    nlinarith [key, Nat.zero_le (card X * (w + 2) ^ 2 * card w613442), Nat.zero_le (card X * (w + 2) ^ 2 * card w881715)]

end
end w357961.v810778.v335278

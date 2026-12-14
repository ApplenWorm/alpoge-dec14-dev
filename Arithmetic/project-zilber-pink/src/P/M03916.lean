module

public import P.M38355
public import P.M12743

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w891550
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype W₀]
  {D : w974874 B} (t : w771790 D Z W) (T : w889322 B Z W V X) (T₀ : w889322 B Z₀ W₀ V X₀) (s : B → Finset Z₀)

variable (Z₀ W₀) in
abbrev w014574 : Type := W₀ × (Z₀ → t.w084172) × Option Z₀

def w297283 (D : w974874 B) (b : B) (ι : Z₀) : Option Z₀ := if D.pt b = true then some ι else none

variable (Z₀ W₀) in
def v828609 (b : B) : Finset (w014574 Z₀ W₀ t) := univ ×ˢ univ ×ˢ if D.pt b = true then univ else {none}

def w439389 : (∀ p, w933840 (fun v => X v × X₀ v) (fun _ : D.A => w014574 Z₀ W₀ t) p) → ℚ :=
  ((T.w595371 T₀).v829320 D.node (v828609 Z₀ W₀ t)).v038025 (fun b z => (t.u b (z.2.2.1 z.1.2) z.1.1, z.2.1))
    fun b z => t.θ b (z.2.2.1 z.1.2) z.1.1 * v777704 (z.1.2 ∈ s b) * v777704 (z.2.2.2 = w297283 D b z.1.2)

variable (X X₀ Z₀ W₀) in
abbrev w747259 : Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (B → Z₀ → t.w084172)

def w185648 (h : w747259 Z₀ W₀ X X₀ t) (b : B) : w014574 Z₀ W₀ t :=
  (h.1.2.2 b, h.2 b, w297283 D b (h.1.2.1 b))

def w890550 (h : w747259 Z₀ W₀ X X₀ t) : ℚ :=
  v777704 (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    w044568 t T (fun b => h.2 b (h.1.2.1 b)) fun v => (h.1.1 v).1)

def w317389 : ∀ p, w747259 Z₀ W₀ X X₀ t → w933840 (fun v => X v × X₀ v) (fun _ : Q D => w014574 Z₀ W₀ t) p → ℚ
  | .inl v, h, x => v777704 (x = h.1.1 v)
  | .inr q, h, x => v777704 (q.isLeft → x = w185648 t h (v253188 D q))

def w644997 {Y : V → Type} {M : Type} : ∀ p : V ⊕ D.A,
    w933840 Y (fun _ : Q D => M) (Sum.map id Sum.inl p) → w933840 Y (fun _ : D.A => M) p
  | .inl _, x => x
  | .inr _, x => x

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem w838747 {A M : Type} (node : A → B) (w801339 : B → Finset M) (z : B → Z × M) (w : B → W)
    (x : ∀ p, w933840 X (fun _ : A => M) p) : T.v829320 node w801339 z w x =
      v777704 ((∀ b, (z b).2 ∈ w801339 b) ∧ ∀ a, x (.inr a) = (z (node a)).2) *
        T (fun b => (z b).1) w fun v => x (.inl v) := by
  simp only [w889322.v829320, v777704]
  split_ifs <;> simp

private theorem w652199 (b : B) (w : W₀) (l : Z₀ → t.w084172) (ι : Z₀) :
    (w, l, w297283 D b ι) ∈ v828609 Z₀ W₀ t b := by
  unfold v828609 w297283; split_ifs <;> simp

theorem w864106 (x : ∀ p, w933840 (fun v => X v × X₀ v) (fun _ : Q D => w014574 Z₀ W₀ t) p) :
    v840495 (w890550 t T T₀ s) (w317389 t) x =
      w439389 t T T₀ s fun p => w644997 p (x (Sum.map id Sum.inl p)) := by
  rw [w439389, w889322.v038025]
  refine Eq.trans ?_ (Fintype.sum_of_injective
    (fun (i : (((B → Z₀) × (B → W₀)) × (B → Z₀ → t.w084172)) × (B → Z)) b =>
      ((i.2 b, i.1.1.1 b), i.1.1.2 b, i.1.2 b, w297283 D b (i.1.1.1 b))) (fun i j h => ?_) _ _
      (fun z hz => ?_) fun _ => rfl)
  · simp only [v840495, Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single (fun v => x (.inl v)) fun w139685 hxv =>
      sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by
        obtain ⟨v, w573381⟩ := Function.ne_iff.1 hxv
        rw [Fintype.prod_sum_type, prod_eq_zero (mem_univ v) (w689352 fun e => w573381 e.symm), zero_mul,
          mul_zero]]
    refine sum_congr rfl fun z0 _ => sum_congr rfl fun w579066 _ => sum_congr rfl fun l _ => ?_
    simp only [w890550, w044568, w889322.v038025, mul_sum, sum_mul]
    refine sum_congr rfl fun w476996 _ => ?_
    simp [w838747, w889322.w595371, w357961.w595371, w644997, w652199, Fintype.prod_sum_type, w317389, w185648, v253188,
      prod_mul_distrib, w781523, Sum.forall]
    ring
  · obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := i
    obtain ⟨⟨⟨a', b'⟩, c'⟩, d'⟩ := j
    simp only [funext_iff, Prod.mk.injEq, forall_and] at h ⊢
    exact ⟨⟨⟨h.1.2, h.2.1⟩, h.2.2.1⟩, h.1.1⟩
  · obtain ⟨b, hb⟩ : ∃ b, (z b).2.2.2 ≠ w297283 D b (z b).1.2 := by
      by_contra! H
      exact hz ⟨(((fun b => (z b).1.2, fun b => (z b).2.1), fun b => (z b).2.2.1),
        fun b => (z b).1.1),
        funext fun b => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (H b).symm))⟩
    rw [prod_eq_zero (mem_univ b) (by rw [w689352 hb, mul_zero]), zero_mul]

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem w733536 {b : B} (hb : ¬D.pt b = true) : Real.log (v828609 Z₀ W₀ t b).card ≤
    Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.w084172) := by
  rw [v828609, if_neg hb]
  simp only [card_product, card_univ, card_singleton, mul_one, Fintype.card_fun, Nat.cast_mul,
    Nat.cast_pow]
  rcases (Fintype.card W₀).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, zero_mul, Real.log_zero, zero_add]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  · rw [Real.log_mul (Nat.cast_pos.2 h).ne' (pow_ne_zero _ (Nat.cast_pos.2 Fintype.card_pos).ne'),
      Real.log_pow]

def w211781 {Y : V → Type} {M : Type} : ∀ p : V ⊕ Q D, w933840 Y (fun _ : Q D => M) p → Option M
  | .inl _, _ => none
  | .inr _, x => some x

def w962799 (p : V ⊕ Q D) (h : w747259 Z₀ W₀ X X₀ t)
    (x : w933840 (fun v => X v × X₀ v) (fun _ : Q D => w014574 Z₀ W₀ t) p) : ℚ :=
  w317389 t p h x * v777704 (∀ b, p ∈ w764941 V (fun q => v253188 D q = b) → w211781 p x = some (w185648 t h b))

def w140197 (Z₀ V : Type) [Fintype Z₀] [DecidableEq Z₀] [Fintype V] :
    (V ⊕ Q D → D.J → Z₀ → t.w806956) → ℚ :=
  w917848 (fun _ : D.J => Z₀ → t.w806956) fun j => w764941 V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)

def w808868 : w501933 Z₀ W₀ X X₀ t ≃ w747259 Z₀ W₀ X X₀ t × (D.J → Z₀ → t.w806956) where
  toFun h := ((h.1, fun b ι => (h.2 ι).1 b), fun j ι => (h.2 ι).2 j)
  invFun h := (h.1.1, fun ι => (fun b => h.1.2 b ι, fun j => h.2 j ι))
  left_inv _ := rfl
  right_inv _ := rfl

theorem w558447 :
    v949032 (w524283 t T T₀ s ∅) (w595371 (v840495 (w890550 t T T₀ s) (w962799 t)) (w140197 t Z₀ V)) := by
  rw [w140197, w917848, w203622]
  refine w497049 (w808868 t) (fun h => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.w787579 (fun y => (y, fun _ _ => Classical.arbitrary _)) fun h _ y => by
      simp [w803113, w962799, w317389, w514807, w808868]
  refine Loc.w384789 (w253085 eq_equivalence (w670536
    (fun j => w764941 V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)) (.inr q)))
    (fun h => (w185648 t (w808868 t h).1 (v253188 D q), (w808868 t h).2))
    (fun y o => v777704 (q.isLeft → o.1.2 = y.1.1) * v777704 (w165908 ∅ q → some o.1.1 = y.1.2.2) *
      v777704 (o.2.1 = fun ι => w519636 t q (fun _ => y.1.2.1 ι, fun j => y.2 j ι))) ?_
    (fun h _ y => ?_) fun h _ o => ?_
  · rintro ⟨y, l⟩ ⟨y', l'⟩ ⟨h1, hl⟩
    simp only [w514807] at h1 hl
    subst h1
    rcases q with a | j | j <;> simp [w519636, hl]
  · simp only [w962799, w317389, w211781, w049142, Option.some_inj, ← w935483]
    exact w279204 ⟨fun k => ⟨k.1.2 _ rfl, k.2⟩,
      fun k => ⟨⟨fun _ => k.1, fun b hb => hb ▸ k.1⟩, k.2⟩⟩
  · have hg : w165908 ∅ q → (w185648 t (w808868 t h).1 (v253188 D q)).2.2 = some (h.1.2.1 (v253188 D q)) :=
      fun hH => if_pos (hH.resolve_left (w798362 q)).2
    simp only [w803113, gen, w346920 t (w798362 q)]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (w279204 (imp_congr_right fun hH => by
      rw [hg hH, Option.some_inj]))) (congrArg (fun k => v777704 (o.2.1 = k)) (funext fun ι => by
        rcases q with a | j | j <;> rfl))

variable {ε γ₀ Φ : ℝ} (hD : D.w767388 ε γ₀) (F : Flat) (y : V → v297605)
include hD

omit [Fintype B] [DecidableEq V] in
theorem w431261 (b : B) : (w764941 V fun q : Q D => q.isLeft ∧ v253188 D q = b).Nonempty := by
  obtain ⟨a, rfl⟩ := hD.w069986 b
  exact ⟨.inr (.inl a), w049142.2 ⟨rfl, rfl⟩⟩

theorem w823633 [Fintype W]
    (hΦ : w952187 F.tov412880 (T.w595371 T₀) y D.node D.pos Φ fun b => w772680 (D.v048733 b))
    (h0 : w524283 t T T₀ s ∅ ≠ 0) : F.val (w156992 (w524283 t T T₀ s ∅) (D.w357705 y)) ≤
      Φ + (∑ b, w772680 (D.v048733 b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.v125779 b := by
  have hres := w558447 t T T₀ s
  have hK : v840495 (w890550 t T T₀ s) (w962799 t) ≠ 0 := fun h =>
    hres.v915263 h0 (by rw [h]; funext; simp [w595371])
  have hf : ∀ b, ∀ u ∈ w764941 V (fun q : Q D => q.isLeft ∧ v253188 D q = b), ∀ (h : w747259 Z₀ W₀ X X₀ t) x,
      w317389 t u h x ≠ 0 → w211781 u x = some (w185648 t h b) := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (w760929 v)
    · obtain ⟨hl, rfl⟩ := w049142.1 hu
      exact congrArg some (w178045 hx hl)
  have hL : w439389 t T T₀ s ≠ 0 := fun h => w888606 (w431261 hD)
    (fun b => w561410 fun q h => h.2) hf hK (funext fun z => by rw [w864106, h]; rfl)
  obtain ⟨N, hN, v1⟩ : ∃ N ≤ (0 : ℝ), F.val (w156992 (v840495 (w890550 t T T₀ s) (w962799 t)) (D.w357705 y)) ≤
      F.val (w156992 (v840495 (w890550 t T T₀ s) (w317389 t)) (D.w357705 y)) + N := by
    refine ⟨_, mul_nonpos_iff.2 (.inr ⟨sum_nonpos fun b _ => ?_, Real.log_natCast_nonneg _⟩),
      w850108 F _ _ (fun _ => w211781) (fun b h => some (w185648 t h b)) (w431261 hD)
        (fun b => w561410 fun q h => h.2) hf⟩
    rw [w823426, w823426, w002292]
    linarith [w378221 hD (r := fun q => v253188 D q = b) fun _ h => h]
  have v3 := F.w493881 (Sum.map id Sum.inl) (v840495 (w890550 t T T₀ s) (w317389 t)) (w439389 t T T₀ s)
    (fun _ _ => 1) w644997 (fun z => by rw [w864106]; simp) (D.w357705 y)
  rw [show D.w357705 y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from
    funext fun p => by cases p <;> rfl] at v3
  have w490815 : F.val (w156992 (w439389 t T T₀ s) (Sum.elim y D.pos)) ≤
      Φ + ∑ b, w772680 (D.v048733 b) * Real.log (v828609 Z₀ W₀ t b).card := hΦ _ _ _ _ hL
  have w269817 : ∑ b, w772680 (D.v048733 b) * Real.log (v828609 Z₀ W₀ t b).card ≤
      ∑ b, (w772680 (D.v048733 b) * Real.log (Fintype.card W₀) +
        Fintype.card Z₀ * (w772680 (D.v048733 b) * Real.log (Fintype.card t.w084172))) :=
    sum_le_sum fun b _ => by
      by_cases hb : D.pt b = true
      · simp [hD.w149532 b hb]
      · nlinarith [w733536 (Z₀ := Z₀) (W₀ := W₀) t hb, w849396 (w711922 (D := D) b)]
  rw [sum_add_distrib] at w269817
  have v6 : F.val (w156992 (w140197 t Z₀ V) (D.w357705 y)) =
      ∑ j, (Fintype.card Z₀ : ℝ) * (D.v725453 j * Real.log (Fintype.card t.w806956)) := by
    rw [w140197, w763026]
    exact sum_congr rfl fun j _ => by
      rw [w823426, w498748, Fintype.card_fun, Nat.cast_pow, Real.log_pow]; ring
  rw [w614943, sum_mul, mul_add, mul_sum, mul_sum]
  linarith [F.v163401 hres (D.w357705 y),
    F.v904578 (v840495 (w890550 t T T₀ s) (w962799 t)) (w140197 t Z₀ V) (D.w357705 y)]

end w357961.v174784.w891550

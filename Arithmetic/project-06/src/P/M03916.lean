module

public import P.M38355
public import P.M12743

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w891550
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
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

def w185648 (h : w747259 Z₀ W₀ X X₀ t) (b : B) : w014574 Z₀ W₀ t := (h.1.2.2 b, h.2 b, w297283 D b (h.1.2.1 b))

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
      v777704 ((∀ b, (z b).2 ∈ w801339 b) ∧ ∀ a, x (.inr a) = (z (node a)).2) * T (fun b => (z b).1) w fun v => x (.inl v) := by
  rw [w889322.v829320, v777704, ite_mul, one_mul, zero_mul]
  congr

theorem w864106 (x : ∀ p, w933840 (fun v => X v × X₀ v) (fun _ : Q D => w014574 Z₀ W₀ t) p) :
    v840495 (w890550 t T T₀ s) (w317389 t) x = w439389 t T T₀ s fun p => w644997 p (x (Sum.map id Sum.inl p)) := by
  let e : ((B → Z₀) × (B → W₀)) × (B → Z₀ → t.w084172) × (B → Z) → B → (Z × Z₀) × w014574 Z₀ W₀ t :=
    fun k b => ((k.2.2 b, k.1.1 b), k.1.2 b, k.2.1 b, w297283 D b (k.1.1 b))
  have he : Function.Injective e := fun k k' h => by
    simp only [e, funext_iff, Prod.ext_iff] at h ⊢
    exact ⟨⟨fun b => (h b).1.2, fun b => (h b).2.1⟩, fun b => (h b).2.2.1, fun b => (h b).1.1⟩
  rw [w439389, w889322.v038025, ← Fintype.sum_of_injective e he _ _ (fun z hz => ?_) fun _ => rfl]
  · rw [v840495, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := _ × _),
      Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_]
    · refine sum_congr rfl fun w174216 _ => ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun l _ => ?_
      have hmem : ∀ b, (w174216.2 b, l b, w297283 D b (w174216.1 b)) ∈ v828609 Z₀ W₀ t b := fun b => by
        by_cases hb : D.pt b = true <;> simp [v828609, w297283, hb]
      simp only [w890550, w044568, w889322.v038025, Fintype.prod_sum_type, w317389, w781523, e, w838747, w889322.w595371, w595371,
        w644997, mul_sum, sum_mul, prod_mul_distrib, Sum.map_inl, Sum.map_inr, id]
      refine sum_congr rfl fun z _ => ?_
      have key : (∀ q : Q D, q.isLeft → x (.inr q) = w185648 t ((fun v => x (.inl v), w174216), l) (v253188 D q)) ↔ _ :=
        ⟨fun k => And.intro hmem fun a => k (.inl a) rfl,
          fun k => Sum.forall.2 ⟨fun a _ => k.2 a, fun _ h => nomatch h⟩⟩
      rw [w279204 key]
      simp only [w185648, v253188, Sum.elim_inl, implies_true, w841908]
      ring
    · obtain ⟨v, w573381⟩ := Function.ne_iff.1 hξ
      exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
        mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (w689352 w573381.symm))
  · have : ∃ b, (z b).2.2.2 ≠ w297283 D b (z b).1.2 := by
      by_contra! k
      exact hz ⟨((fun b => (z b).1.2, fun b => (z b).2.1), fun b => (z b).2.2.1, fun b => (z b).1.1),
        funext fun b => by simp only [e, ← k b]⟩
    obtain ⟨b, hb⟩ := this
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ b) (by rw [w689352 hb, mul_zero])) _

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem w733536 {b : B} (hb : ¬D.pt b = true) : Real.log (v828609 Z₀ W₀ t b).card ≤
    Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.w084172) := by
  have hl : 0 ≤ Fintype.card Z₀ * Real.log (Fintype.card t.w084172) := by
    have := Real.log_natCast_nonneg (Fintype.card t.w084172)
    positivity
  simp only [v828609, hb, card_product, card_univ, Fintype.card_fun, Bool.false_eq_true, ite_false, card_singleton,
    mul_one, Nat.cast_mul, Nat.cast_pow]
  rcases Nat.eq_zero_or_pos (Fintype.card W₀) with h | h
  · simpa [h] using hl
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]

def w211781 {Y : V → Type} {M : Type} : ∀ p : V ⊕ Q D, w933840 Y (fun _ : Q D => M) p → Option M
  | .inl _, _ => none
  | .inr _, x => some x

def w962799 (p : V ⊕ Q D) (h : w747259 Z₀ W₀ X X₀ t)
    (x : w933840 (fun v => X v × X₀ v) (fun _ : Q D => w014574 Z₀ W₀ t) p) : ℚ :=
  w317389 t p h x * v777704 (∀ b, p ∈ w764941 V (fun q => v253188 D q = b) → w211781 p x = some (w185648 t h b))

def w140197 (Z₀ V : Type) [Fintype Z₀] [DecidableEq Z₀] [Fintype V] : (V ⊕ Q D → D.J → Z₀ → t.w806956) → ℚ :=
  w917848 (fun _ : D.J => Z₀ → t.w806956) fun j => w764941 V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)

def w808868 : w501933 Z₀ W₀ X X₀ t ≃ w747259 Z₀ W₀ X X₀ t × (D.J → Z₀ → t.w806956) where
  toFun h := ((h.1, fun b ι => (h.2 ι).1 b), fun j ι => (h.2 ι).2 j)
  invFun h := (h.1.1, fun ι => (fun b => h.1.2 b ι, fun j => h.2 j ι))
  left_inv _ := rfl
  right_inv _ := rfl

theorem w558447 : v949032 (w524283 t T T₀ s ∅) (w595371 (v840495 (w890550 t T T₀ s) (w962799 t)) (w140197 t Z₀ V)) := by
  rw [w524283, w140197, w917848, w203622]
  refine w497049 (w808868 t) (fun _ => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.w787579 (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [w803113, w962799, w317389, w514807, w808868]
  refine Loc.w384789 (w253085 eq_equivalence (w670536
      (fun j => w764941 V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)) (.inr q)))
    (fun h => (w185648 t (w808868 t h).1 (v253188 D q), (w808868 t h).2))
    (fun (y : w014574 Z₀ W₀ t × (D.J → Z₀ → t.w806956)) (x : w131897 Z₀ W₀ t) => v777704 (q.isLeft → x.1.2 = y.1.1) *
      v777704 (w165908 ∅ q → some x.1.1 = y.1.2.2) *
        v777704 (x.2.1 = fun ι => w519636 t q (fun _ => y.1.2.1 ι, fun j => y.2 j ι))) ?_ (fun h _ y => ?_)
    fun h _ x => ?_
  · rintro ⟨μ, m⟩ ⟨μ', m'⟩ ⟨rfl, hm⟩
    rcases q with a | j | j
    · rfl
    · simp only [w519636, show m j = m' j from hm j (by simp)]
    · simp only [w519636, show m j = m' j from hm j (by simp)]
  · rw [w935483, w962799, w317389, ← w935483]
    congr 1
    refine w279204 ⟨fun k => Option.some.inj (k.2 _ (w049142.2 rfl)), fun k => ⟨fun _ => k, fun b hb => ?_⟩⟩
    exact w049142.1 hb ▸ congrArg some k
  · simp only [w803113, gen, w346920 t (w798362 q)]
    congr 2
    · refine w279204 (forall_congr' fun hq => ?_)
      have w167635 : D.pt (v253188 D q) = true := (hq.resolve_left (w798362 q)).2
      simp [w185648, w297283, w808868, w167635]
    · rcases q with a | j | j <;> rfl

variable {ε γ₀ Φ : ℝ} (hD : D.w767388 ε γ₀) (F : Flat) (y : V → v297605)
include hD

omit [Fintype B] [DecidableEq V] in
theorem w431261 (b : B) : (w764941 V fun q : Q D => q.isLeft ∧ v253188 D q = b).Nonempty :=
  let ⟨a, ha⟩ := hD.w069986 b
  ⟨.inr (.inl a), w049142.2 ⟨rfl, ha⟩⟩

theorem w823633 [Fintype W] (hΦ : w952187 F.tov412880 (T.w595371 T₀) y D.node D.pos Φ fun b => w772680 (D.v048733 b))
    (h0 : w524283 t T T₀ s ∅ ≠ 0) : F.val (w156992 (w524283 t T T₀ s ∅) (D.w357705 y)) ≤
      Φ + (∑ b, w772680 (D.v048733 b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.v125779 b := by
  have hsub : ∀ b, (w764941 V fun q : Q D => q.isLeft ∧ v253188 D q = b) ⊆ w764941 V fun q => v253188 D q = b :=
    fun b => w561410 fun _ h => h.2
  have w561876 : ∀ b, ∀ u ∈ w764941 V fun q : Q D => q.isLeft ∧ v253188 D q = b, ∀ (h : w747259 Z₀ W₀ X X₀ t) x,
      w317389 t u h x ≠ 0 → w211781 u x = some (w185648 t h b) := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (w760929 v)
    · obtain ⟨hq, rfl⟩ := w049142.1 hu
      exact congrArg some (w178045 hx hq)
  have hres := w558447 t T T₀ s
  have h1 : v840495 (w890550 t T T₀ s) (w962799 t) ≠ 0 := fun h =>
    hres.v915263 h0 (by rw [h]; exact funext fun _ => zero_mul _)
  have h2 : w439389 t T T₀ s ≠ 0 := fun h => w888606 (w431261 hD) hsub w561876 h1
    (funext fun x => by rw [w864106, h]; rfl)
  have v1 : F.val (w156992 (w439389 t T T₀ s) (Sum.elim y D.pos)) ≤ _ := hΦ _ _ _ _ h2
  have v2 := F.w493881 (Sum.map id Sum.inl) (v840495 (w890550 t T T₀ s) (w317389 t)) (w439389 t T T₀ s) (fun _ _ => 1)
    w644997 (fun x => by rw [w864106, prod_const_one, one_mul]) (D.w357705 y)
  rw [show D.w357705 y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from funext fun p => by cases p <;> rfl] at v2
  have v3 : ∑ b, w772680 (D.v048733 b) * Real.log (v828609 Z₀ W₀ t b).card ≤ ∑ b, w772680 (D.v048733 b) *
      (Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.w084172)) := sum_le_sum fun b _ => by
    by_cases hb : D.pt b = true
    · rw [hD.w149532 b hb, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (w733536 t hb) (w849396 (w711922 b))
  have w490815 := w850108 F (D.w357705 y) (w890550 t T T₀ s) (fun _ => w211781) (fun b h => some (w185648 t h b))
    (w431261 hD) hsub w561876
  simp only [w823426, w002292] at w490815
  have w269817 := mul_nonpos_of_nonpos_of_nonneg
    (sum_nonpos (s := univ) fun b _ => sub_nonpos.2 (w378221 (r := fun q => v253188 D q = b) hD fun _ h => h))
    (Real.log_natCast_nonneg (Fintype.card (Option (w014574 Z₀ W₀ t))))
  have v6 : F.val (w156992 (w140197 t Z₀ V) (D.w357705 y)) =
      Fintype.card Z₀ * ∑ j, D.v725453 j * Real.log (Fintype.card t.w806956) := by
    simp only [w140197, w763026, w823426, w498748, Fintype.card_fun, Nat.cast_pow, Real.log_pow, mul_sum,
      mul_left_comm]
  have w623771 : F.val (w156992 (w524283 t T T₀ s ∅) (D.w357705 y)) ≤ _ := (F.v163401 hres _).trans (F.v904578 ..)
  change F.val (w156992 (v840495 (w890550 t T T₀ s) (w962799 t)) _) ≤ _ at w490815
  simp only [← sum_mul] at v3
  simp only [w614943, ← sum_mul] at v6 ⊢
  linarith

end w357961.v174784.w891550

module

public import P.M01068
public import P.M12743

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w891550
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype W₀]
  {D : w974874 B} (t : w771790 D Z W) (T : w889322 B Z W V X) (T₀ : w889322 B Z₀ W₀ V X₀)

def v034729 : (∀ p, w933840 (fun v => X v × X₀ v) (fun _ : Q D => w131897 Z₀ W₀ t) p) → ℚ :=
  v840495 (wt t T T₀ fun _ => univ) (w803113 t (fun _ => True) (w579790 univ) fun q z => z (v253188 D q))

def w154686 : (((∀ v, X₀ v) × (B → Z₀) × (B → W₀)) × (∀ v, X v) × w932335 t) × (Z₀ → w932335 t) ≃
    w501933 Z₀ W₀ X X₀ t × w932335 t where
  toFun h := (((fun v => (h.1.2.1 v, h.1.1.1 v), h.1.1.2), h.2), h.1.2.2)
  invFun h := (((fun v => (h.1.1.1 v).2, h.1.1.2), fun v => (h.1.1.1 v).1, h.2), h.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem w632588 :
    v949032 (w595371 (w595371 (v003468 T₀ fun _ => True) (v089970 t T))
            (w127807 (X := fun (_ : Z₀) _ => w630910 t × v426013 t) fun _ => v493246 t V ∅))
      (w595371 (v493246 t V ∅) (v034729 t T T₀)) := by
  unfold v003468 v089970 v493246 v034729
  rw [w353466 (fun (_ : Z₀) => w262843 t V ∅)]
  simp only [w203622]
  refine w497049 ((w154686 t).trans (w395320 t
    fun (g : (∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) b => some (g.2.1 b))) (fun h => ?_) ?_
  · simp [wt, w154686, w395320, w598421]
  rintro (v | q)
  · refine Loc.w787579 (fun y => (Classical.arbitrary _, y.1.2, y.1.1)) fun h _ y => ?_
    simp [w790459, w468274, w262843, w803113, w154686, w395320, w935483, mul_comm]
  refine Loc.w787579 (fun y => (y.2 y.1.1.1, y.1.1,
    Function.update (fun ι => (y.2 ι).1) y.1.1.1 y.1.2.1, y.1.2.2)) fun h _ y => ?_
  obtain ⟨⟨⟨x₀, z, w⟩, w139685, en⟩, σ⟩ := h
  obtain ⟨⟨⟨ι, w'⟩, k, o⟩, κ⟩ := y
  simp only [w790459, w468274, w262843, w803113, gen, Sum.elim_inr, Equiv.trans_apply, w154686, w395320,
    Equiv.coe_fn_mk, w991290 t (w798362 q), w042226, Option.elim_some]
  rw [w879193 t (fun b => some (z b)) (en, σ) q rfl]
  by_cases hι : ι = z (v253188 D q)
  · subst hι
    rw [v135461, w488162, w781523, Function.update_self, Function.update_self]
    have : v777704 (∀ i, (κ i).1 = w519636 t q (σ i)) = v777704 (_ ∧ _) :=
      w279204 ⟨fun h => ⟨h (z (v253188 D q)), fun i (_ : i ≠ _) => h i⟩, fun h i => by
        by_cases hi : i = z (v253188 D q); exacts [hi ▸ h.1, h.2 i hi]⟩
    rw [this, w935483]
    ring
  · simp [hι]

def w750383 {Y : V → Type} (ι : Z₀) : ∀ p : V ⊕ Q D, w933840 Y (fun _ : Q D => w131897 Z₀ W₀ t) p → Z₀
  | .inl _, _ => ι
  | .inr _, x => x.1.1

theorem w017879 (z₀ : B → Z₀) : v034729 t T T₀ = v840495 (wt t T T₀ fun _ => univ) fun p h x =>
    w803113 t (w165908 univ) (w579790 univ) (fun q z => z (v253188 D q)) p h x *
      v777704 (∀ b, p ∈ w764941 V (fun q => v253188 D q = b) → w750383 t (z₀ b) p x = h.1.2.1 b) := by
  unfold v034729
  congr 1
  funext p h x
  rcases p with v | q
  · simp [w803113]
  · by_cases hq : x.1.1 = h.1.2.1 (v253188 D q) <;> simp [w803113, gen, w750383, hq]

omit [Fintype B] [DecidableEq B] in
theorem w159161 {a : D.A} (ha : D.w834556 a) : w165908 univ (.inl a : Q D) := by
  rcases ha with h | h
  exacts [.inl ⟨_, mem_univ _, (Option.ne_none_iff_exists'.1 h).choose_spec⟩, .inr ⟨rfl, h⟩]

variable {ε γ₀ : ℝ} (hD : D.w767388 ε γ₀) (F : Flat) (y : V → v297605)
include hD

omit [Fintype B] [DecidableEq V] in
theorem w855745 (b : B) : (w764941 V fun q : Q D => w165908 univ q ∧ v253188 D q = b).Nonempty := by
  obtain ⟨a, rfl, ha⟩ := (hD.w784104 b).1
  exact ⟨.inr (.inl a), w049142.2 ⟨w159161 ha, rfl⟩⟩

theorem w200630 (b : B) :
    w772680 (w986322 D '' {q | v253188 D q = b}) - w772680 (w986322 D '' {q | w165908 univ q ∧ v253188 D q = b}) ≤ ε := by
  have h2 : w772680 (D.pos '' {a | D.node a = b ∧ D.w834556 a}) ≤
      w772680 (w986322 D '' {q | w165908 univ q ∧ v253188 D q = b}) :=
    w217900 (by rintro _ ⟨a, ⟨rfl, ha⟩, rfl⟩; exact ⟨.inl a, ⟨w159161 ha, rfl⟩, rfl⟩)
      (w559845 _)
  linarith [(hD.w784104 b).2, w378221 hD (r := (v253188 D · = b)) fun _ => id]

theorem w402935 (z₀ : B → Z₀) (h0 : v034729 t T T₀ ≠ 0) : w524283 t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (w156992 (v034729 t T T₀) (D.w357705 y)) ≤
      F.val (w156992 (w524283 t T T₀ (fun _ => univ) univ) (D.w357705 y)) +
      Fintype.card B * ε * Real.log (Fintype.card Z₀) := by
  have hS := w855745 (V := V) hD
  have w962639 : ∀ b, w764941 V (fun q : Q D => w165908 univ q ∧ v253188 D q = b) ⊆ w764941 V fun q => v253188 D q = b :=
    fun b => w561410 fun _ h => h.2
  have hf : ∀ b, ∀ u ∈ w764941 V (fun q : Q D => w165908 univ q ∧ v253188 D q = b), ∀ (h : w501933 Z₀ W₀ X X₀ t) x,
      w803113 t (w165908 univ) (w579790 univ) (fun q z => z (v253188 D q)) u h x ≠ 0 →
        w750383 t (z₀ b) u x = h.1.2.1 b := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (w760929 v)
    obtain ⟨hq, rfl⟩ := w049142.1 hu
    exact w178045 (right_ne_zero_of_mul (left_ne_zero_of_mul hx)) hq
  rw [w017879 t T T₀ z₀] at h0 ⊢
  have key := w850108 F (D.w357705 y) (wt t T T₀ fun _ => univ) (fun b => w750383 t (z₀ b))
    (fun b (h : w501933 Z₀ W₀ X X₀ t) => h.1.2.1 b) hS w962639 hf
  refine ⟨w888606 hS w962639 hf h0, key.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)))⟩
  simp only [w823426]
  simpa using sum_le_card_nsmul univ _ ε fun b _ => w200630 hD b

theorem w888164 (h0 : T₀ ≠ 0) (hact : t.w088085 T ≠ 0) : w524283 t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (w156992 (T₀.v276697 D.node) (Sum.elim y D.pos)) + F.val (w156992 (t.w088085 T) (D.w357705 y)) ≤
      F.val (w156992 (w524283 t T T₀ (fun _ => univ) univ) (D.w357705 y)) +
        Fintype.card B * ε * Real.log (Fintype.card Z₀) +
          (1 - Fintype.card Z₀) * ∑ b, t.v125779 b := by
  obtain ⟨z₀, -⟩ := Function.ne_iff.1 h0
  have hc := (w021784 (D := D) T₀).v915263 (w081962 (w977922 T₀ hD.w069986 h0) _)
  have ha := (w788655 t T).v915263 hact
  have he := w885242 (V := V) t
  have hR := (w632588 t T T₀).v915263 (w085598 (w085598 hc ha) (w388647 fun _ => he))
  have hf : v034729 t T T₀ ≠ 0 := fun h => hR (by funext x; simp [w595371, h])
  obtain ⟨hn, w573381⟩ := w402935 t T T₀ hD F y z₀ hf
  have h1 := F.v163401 (w632588 t T T₀) (D.w357705 y)
  rw [F.mul _ _ _ (w085598 hc ha) (w388647 fun _ => he), F.mul _ _ _ hc ha,
    F.w127807 _ (fun _ => he),
    F.mul _ _ _ he hf, le_antisymm (w832524 t hD F y) (w765207 t F y)] at h1
  have h2 := F.v163401 (w021784 (D := D) T₀) (D.w357705 y)
  rw [F.push', show D.w357705 y ∘ Sum.map id Sum.inl = Sum.elim y D.pos by
    funext p; rcases p with v | a <;> rfl] at h2
  simp only [sum_const, card_univ, nsmul_eq_mul] at h1
  exact ⟨hn, by linarith [F.v163401 (w788655 t T) (D.w357705 y)]⟩

end w357961.v174784.w891550

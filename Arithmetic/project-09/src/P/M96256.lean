module

public import P.M01068
public import P.M12743

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w891550
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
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
    v949032 (w595371 (w595371 (v003468 T₀ fun _ => True) (v089970 t T)) (w127807 (X := fun (_ : Z₀) _ => w630910 t × v426013 t) fun _ => v493246 t V ∅))
      (w595371 (v493246 t V ∅) (v034729 t T T₀)) := by
  simp only [v003468, v089970, v493246, v034729, w353466, w203622]
  refine w497049 ((w154686 t).trans (w395320 t fun g b => some (g.2.1 b))) (fun h => ?_) ?_
  · simp [wt, w395320, w598421, w154686]
  rintro (v | q)
  · refine Loc.w787579 (fun x => (Classical.arbitrary _, x.1.2, x.1.1)) fun h _ x => ?_
    simp [w790459, w468274, w262843, w803113, w395320, w154686, w935483, mul_comm]
  refine Loc.w787579 (fun x : ((Z₀ × W₀) × w630910 t × v426013 t) × (Z₀ → w630910 t × v426013 t) => (x.2 x.1.1.1, x.1.1,
    Function.update (fun ι => (x.2 ι).1) x.1.1.1 x.1.2.1, x.1.2.2)) fun h _ x => ?_
  simp only [w790459, w468274, w262843, w803113, gen, v135461, Sum.elim_inr, Equiv.trans_apply, w395320, w154686,
    Equiv.coe_fn_mk, w042226, Option.elim_some, w991290 t (w798362 q), w781523, forall_true_left]
  by_cases e : x.1.1.1 = h.1.1.2.1 (v253188 D q)
  · have hk := w879193 t (fun b => some (h.1.1.2.1 b)) (h.1.2.2, h.2) q rfl
    have w264725 : v777704 (∀ ι, (x.2 ι).1 = w519636 t q (h.2 ι)) =
        v777704 ((x.2 x.1.1.1).1 = w519636 t q (h.2 x.1.1.1)) *
          v777704 (∀ ι, ι ≠ x.1.1.1 → (x.2 ι).1 = w519636 t q (h.2 ι)) := by
      rw [← w935483]
      refine w279204 ⟨fun k => ⟨k _, fun ι _ => k ι⟩, fun k ι => ?_⟩
      by_cases hι : ι = x.1.1.1
      exacts [hι ▸ k.1, k.2 ι hι]
    simp only [congrFun hk, ← e, Function.update_self, w264725]
    rw [w488162 t (fun ι => (x.2 ι).1) fun ι => w519636 t q (h.2 ι)]
    ring
  · simp [w689352 e]

def w750383 {Y : V → Type} (ι : Z₀) : ∀ p : V ⊕ Q D, w933840 Y (fun _ : Q D => w131897 Z₀ W₀ t) p → Z₀
  | .inl _, _ => ι
  | .inr _, x => x.1.1

theorem w017879 (z₀ : B → Z₀) : v034729 t T T₀ = v840495 (wt t T T₀ fun _ => univ) fun p h x =>
    w803113 t (w165908 univ) (w579790 univ) (fun q z => z (v253188 D q)) p h x *
      v777704 (∀ b, p ∈ w764941 V (fun q => v253188 D q = b) → w750383 t (z₀ b) p x = h.1.2.1 b) := by
  rw [v034729]
  congr 1
  funext p h x
  rcases p with v | q
  · simp [w803113]
  · by_cases e : x.1.1 = h.1.2.1 (v253188 D q) <;> simp [w803113, gen, w750383, e]

omit [Fintype B] [DecidableEq B] in
theorem w159161 {a : D.A} (ha : D.w834556 a) : w165908 univ (.inl a : Q D) :=
  ha.imp (fun h => let ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h; ⟨i, mem_univ i, hi⟩) fun h => ⟨rfl, h⟩

variable {ε γ₀ : ℝ} (hD : D.w767388 ε γ₀) (F : Flat) (y : V → v297605)
include hD

omit [Fintype B] [DecidableEq V] in
theorem w855745 (b : B) : (w764941 V fun q : Q D => w165908 univ q ∧ v253188 D q = b).Nonempty :=
  let ⟨a, ha, h⟩ := (hD.w784104 b).1
  ⟨.inr (.inl a), w049142.2 ⟨w159161 h, ha⟩⟩

theorem w200630 (b : B) : w772680 (w986322 D '' {q | v253188 D q = b}) - w772680 (w986322 D '' {q | w165908 univ q ∧ v253188 D q = b}) ≤ ε := by
  have h : w772680 (D.pos '' {a | D.node a = b ∧ D.w834556 a}) ≤ w772680 (w986322 D '' {q | w165908 univ q ∧ v253188 D q = b}) := by
    refine w217900 ?_ (w559845 _)
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨.inl a, ⟨w159161 ha.2, ha.1⟩, rfl⟩
  linarith [(hD.w784104 b).2, w378221 (r := fun q => v253188 D q = b) hD fun _ h => h]

theorem w402935 (z₀ : B → Z₀) (h0 : v034729 t T T₀ ≠ 0) : w524283 t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (w156992 (v034729 t T T₀) (D.w357705 y)) ≤ F.val (w156992 (w524283 t T T₀ (fun _ => univ) univ) (D.w357705 y)) +
      Fintype.card B * ε * Real.log (Fintype.card Z₀) := by
  have hsub : ∀ b, (w764941 V fun q : Q D => w165908 univ q ∧ v253188 D q = b) ⊆ w764941 V fun q => v253188 D q = b :=
    fun b => w561410 fun _ h => h.2
  have w561876 : ∀ b, ∀ u ∈ w764941 V fun q : Q D => w165908 univ q ∧ v253188 D q = b, ∀ (h : w501933 Z₀ W₀ X X₀ t) x,
      w803113 t (w165908 univ) (w579790 univ) (fun q z => z (v253188 D q)) u h x ≠ 0 → w750383 t (z₀ b) u x = h.1.2.1 b := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (w760929 v)
    · obtain ⟨hq, rfl⟩ := w049142.1 hu
      exact w178045 (right_ne_zero_of_mul (left_ne_zero_of_mul hx)) hq
  have v1 := w850108 F (D.w357705 y) (wt t T T₀ fun _ => univ) (fun b => w750383 t (z₀ b)) (fun b h => h.1.2.1 b)
    (w855745 hD) hsub w561876
  have v2 := mul_le_mul_of_nonneg_right (sum_le_card_nsmul univ _ ε fun b _ => w200630 hD b)
    (Real.log_natCast_nonneg (Fintype.card Z₀))
  rw [← w017879 t T T₀ z₀, ← w524283] at v1
  simp only [w823426] at v1
  rw [card_univ, nsmul_eq_mul] at v2
  exact ⟨w888606 (w855745 hD) hsub w561876 (w017879 t T T₀ z₀ ▸ h0), by linarith⟩

theorem w888164 (h0 : T₀ ≠ 0) (hact : t.w088085 T ≠ 0) : w524283 t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (w156992 (T₀.v276697 D.node) (Sum.elim y D.pos)) + F.val (w156992 (t.w088085 T) (D.w357705 y)) ≤
      F.val (w156992 (w524283 t T T₀ (fun _ => univ) univ) (D.w357705 y)) +
        Fintype.card B * ε * Real.log (Fintype.card Z₀) + (1 - Fintype.card Z₀) * ∑ b, t.v125779 b := by
  have hc := (w021784 T₀).v915263 (w081962 (w977922 T₀ hD.w069986 h0) _)
  have ha := (w788655 t T).v915263 hact
  have he := w885242 (V := V) t
  have hp : w127807 (X := fun (_ : Z₀) _ => w630910 t × v426013 t) (fun _ => v493246 t V ∅) ≠ 0 := w388647 fun _ => he
  have hres := w632588 t T T₀
  have w491845 : v034729 t T T₀ ≠ 0 := fun h => hres.v915263 (w085598 (w085598 hc ha) hp)
    (by rw [h]; exact funext fun _ => mul_zero _)
  obtain ⟨hN, v1⟩ := w402935 t T T₀ hD F y (Function.ne_iff.1 h0).choose w491845
  refine ⟨hN, ?_⟩
  have v2 := F.v163401 hres (D.w357705 y)
  rw [F.mul _ _ _ (w085598 hc ha) hp, F.mul _ _ _ hc ha, F.mul _ _ _ he w491845, F.w127807 _ fun _ => he,
    le_antisymm (w832524 t hD F y) (w765207 t F y), sum_const, card_univ, nsmul_eq_mul] at v2
  have v3 := F.v163401 (w021784 T₀) (D.w357705 y)
  rw [F.push', show D.w357705 y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from funext fun p => by cases p <;> rfl]
    at v3
  linarith [F.v163401 (w788655 t T) (D.w357705 y)]

end w357961.v174784.w891550

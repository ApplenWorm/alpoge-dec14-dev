module

public import P.M38355

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w891550
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀]
  {D : w974874 B}

def w790459 (hz : Q D → Prop) :
    ∀ p, (∀ v, X₀ v) × (B → Z₀) × (B → W₀) → w933840 X₀ (fun _ : Q D => Z₀ × W₀) p → ℚ
  | .inl v, h, x => v777704 (x = h.1 v)
  | .inr q, h, x => v777704 (q.isLeft → x.2 = h.2.2 (v253188 D q)) * v777704 (hz q → x.1 = h.2.1 (v253188 D q))

def v003468 (T₀ : w889322 B Z₀ W₀ V X₀) (hz : Q D → Prop) :
    (∀ p, w933840 X₀ (fun _ : Q D => Z₀ × W₀) p) → ℚ :=
  v840495 (fun h => T₀ h.2.1 h.2.2 h.1) (w790459 hz)

variable (T₀ : w889322 B Z₀ W₀ V X₀)

theorem w141507 (x : ∀ p, w933840 X₀ (fun _ : Q D => Z₀ × W₀) p) : v003468 T₀ (fun q => q.isLeft) x =
    ∑ z : B → Z₀, ∑ w : B → W₀, v777704 (∀ a, x (.inr (.inl a)) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  simp only [v003468, v840495, Fintype.sum_prod_type, Fintype.prod_sum_type, w790459, v253188, Sum.elim_inl,
    Sum.isLeft_inl, Sum.isLeft_inr, eq_self_iff_true, Bool.false_eq_true, false_implies,
    true_implies, w841908, mul_one, prod_const_one, Prod.ext_iff, forall_and, w935483]
  simp only [prod_mul_distrib, w781523]
  rw [Fintype.sum_eq_single fun v => x (.inl v)]
  · simp only [eq_self_iff_true, implies_true, w841908, one_mul]
    exact Fintype.sum_congr _ _ fun z => Fintype.sum_congr _ _ fun w => by ring
  · exact fun ξ hξ => by simp [w689352 (mt funext hξ.symm)]

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem w988113 (x : ∀ p, w933840 X₀ (fun _ : D.A => Z₀ × W₀) p) : T₀.v276697 D.node x =
    ∑ z : B → Z₀, ∑ w : B → W₀, v777704 (∀ a, x (.inr a) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  refine Fintype.sum_congr _ _ fun z => Fintype.sum_congr _ _ fun w => ?_
  split_ifs with h
  · rw [w147641 h, one_mul]
  · rw [w689352 h, zero_mul]

def w946033 {Y : V → Type} {M : Type} :
    ∀ p : V ⊕ Q D, (∀ p' : V ⊕ D.A, w933840 Y (fun _ => M) p') → w933840 Y (fun _ : Q D => M) p
  | .inl v, z => z (.inl v)
  | .inr q, z => z (.inr (Sum.elim id (Sum.elim D.w392221 D.w392221) q))

theorem w021784 :
    v949032 (push (Sum.map id Sum.inl) (T₀.v276697 D.node)) (v003468 (D := D) T₀ fun _ => True) := by
  have key (z : Z₀) : ∑ ι : Z₀, v777704 (ι = z) = 1 := by simpa using w532218 z fun _ => (1 : ℚ)
  refine (v949032.sub' (T := v003468 T₀ fun q => q.isLeft) w946033 fun z => ?_).trans ?_
  · rw [w141507, w357961.push, w988113] <;> rfl
  unfold v003468
  refine w497049 (Equiv.refl _) (fun _ => rfl) fun p => ?_
  rcases p with v | a | j | j
  iterate 2 exact Loc.w787579 id fun _ _ _ => by simp [w790459]
  all_goals
    refine Loc.v078602 (τ := Z₀) (fun _ _ => 1) (fun y ι => (ι, (y : Z₀ × W₀).2)) fun _ _ _ => ?_
  all_goals simp [w790459, key]

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem w977922 (hD : Function.Surjective D.node) (h0 : T₀ ≠ 0) : T₀.v276697 D.node ≠ 0 := by
  obtain ⟨z, w, ξ, h⟩ : ∃ z w ξ, T₀ z w ξ ≠ 0 := by simpa [funext_iff] using h0
  have key (z' : B → Z₀) (w' : B → W₀) : v777704 (∀ a, (z (D.node a), w (D.node a)) =
      (z' (D.node a), w' (D.node a))) = v777704 (w = w' ∧ z = z') :=
    w279204 ⟨fun hh => ⟨funext (hD.forall.2 fun a => (Prod.mk.inj (hh a)).2),
      funext (hD.forall.2 fun a => (Prod.mk.inj (hh a)).1)⟩, fun ⟨h1, h2⟩ _ => by rw [h1, h2]⟩
  intro hc
  have e := congrFun hc fun | .inl v => ξ v | .inr a => (z (D.node a), w (D.node a))
  simp only [w988113, key, w935483, mul_assoc, w680153, Pi.zero_apply] at e
  exact h e

variable (t : w771790 D Z W) (T : w889322 B Z W V X)

def w468274 : ∀ p, (∀ v, X v) × w932335 t → w933840 X (fun _ : Q D => w630910 t × v426013 t) p → ℚ
  | .inl v, h, x => v777704 (x = h.1 v)
  | .inr q, h, x => w238639 t (w579790 univ q) q (w519636 t q h.2) x.1 x.2

def v089970 : (∀ p, w933840 X (fun _ : Q D => w630910 t × v426013 t) p) → ℚ :=
  v840495 (fun h => w044568 t T h.2.1 h.1) (w468274 t)

def w922785 : ∀ p, w933840 X t.w430632 p → w933840 X (fun _ : Q D => w630910 t × v426013 t) p
  | .inl _, x => x
  | .inr (.inl _), x => ((x, Classical.arbitrary _), Classical.arbitrary _)
  | .inr (.inr (.inl j)), x =>
    (Classical.arbitrary _, Function.update (Classical.arbitrary (v426013 t)) j x)
  | .inr (.inr (.inr _)), x => ((Classical.arbitrary _, x), Classical.arbitrary _)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem w413687 (a : D.A) (l l' : t.w084172) (m : t.w806956) (o : v426013 t) :
    w238639 t (w579790 univ (.inl a)) (.inl a) (l, m) (l', m) o = v777704 (D.w263723 a = none → l' = l) := by
  cases h : D.w263723 a <;> simp [w238639, w579790, w345442, h, post]

theorem w844210 (x : ∀ p, w933840 X t.w430632 p) :
    t.w088085 T x = v089970 t T fun p => w922785 t p (x p) := by
  unfold w771790.w088085
  simp only [v089970, v840495, Fintype.sum_prod_type, Fintype.prod_sum_type, w468274, w922785, w519636,
    w413687, w107285, w948332, mem_univ, w546648, w991290, not_false_eq_true, post,
    Function.update_self, Prod.mk.injEq, eq_self_iff_true, true_and]
  simp only [w781523]
  rw [Fintype.sum_eq_single fun v => x (.inl v)]
  · refine Fintype.sum_congr _ _ fun l => ?_
    rw [Fintype.sum_eq_single fun j => x (.inr (.inr (.inr j)))]
    · simp only [eq_self_iff_true, implies_true, w841908, one_mul, mul_one, w044568]
      split_ifs with hc
      · rw [w147641 hc]; ring
      · rw [w689352 hc]; ring
    · exact fun m hm => by simp [w689352 (mt funext hm.symm)]
  · exact fun ξ hξ => by simp [w689352 (mt funext hξ.symm)]

theorem w788655 : v949032 (t.w088085 T) (v089970 t T) := v949032.sub' (w922785 t) (w844210 t T)

end w357961.v174784.w891550

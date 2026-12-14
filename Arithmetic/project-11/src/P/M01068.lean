module

public import P.M38355

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w891550
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀] {D : w974874 B}

def w790459 (hz : Q D → Prop) : ∀ p, (∀ v, X₀ v) × (B → Z₀) × (B → W₀) → w933840 X₀ (fun _ : Q D => Z₀ × W₀) p → ℚ
  | .inl v, h, x => v777704 (x = h.1 v)
  | .inr q, h, x => v777704 (q.isLeft → x.2 = h.2.2 (v253188 D q)) * v777704 (hz q → x.1 = h.2.1 (v253188 D q))

def v003468 (T₀ : w889322 B Z₀ W₀ V X₀) (hz : Q D → Prop) : (∀ p, w933840 X₀ (fun _ : Q D => Z₀ × W₀) p) → ℚ :=
  v840495 (fun h => T₀ h.2.1 h.2.2 h.1) (w790459 hz)

variable (T₀ : w889322 B Z₀ W₀ V X₀)

theorem w141507 (x : ∀ p, w933840 X₀ (fun _ : Q D => Z₀ × W₀) p) : v003468 T₀ (fun q => q.isLeft) x =
    ∑ z : B → Z₀, ∑ w : B → W₀, v777704 (∀ a, x (.inr (.inl a)) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  rw [v003468, v840495, Fintype.sum_prod_type, Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_,
    Fintype.sum_prod_type]
  · refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    simp only [Fintype.prod_sum_type (α₁ := V), w790459, ← w935483, w781523, implies_true, true_and]
    rw [mul_comm]
    congr 1
    exact w279204 ⟨fun k a => Prod.ext ((k (.inl a)).2 rfl) ((k (.inl a)).1 rfl), fun k => Sum.forall.2
      ⟨fun a => ⟨fun _ => congrArg Prod.snd (k a), fun _ => congrArg Prod.fst (k a)⟩,
        fun _ => ⟨nofun, nofun⟩⟩⟩
  · obtain ⟨v, w573381⟩ := Function.ne_iff.1 hξ
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (w689352 w573381.symm))

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem w988113 (x : ∀ p, w933840 X₀ (fun _ : D.A => Z₀ × W₀) p) : T₀.v276697 D.node x =
    ∑ z : B → Z₀, ∑ w : B → W₀, v777704 (∀ a, x (.inr a) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  simp only [w889322.v276697, v777704, ite_mul, one_mul, zero_mul]

def w946033 {Y : V → Type} {M : Type} :
    ∀ p : V ⊕ Q D, (∀ p' : V ⊕ D.A, w933840 Y (fun _ => M) p') → w933840 Y (fun _ : Q D => M) p
  | .inl v, z => z (.inl v)
  | .inr q, z => z (.inr (Sum.elim id (Sum.elim D.w392221 D.w392221) q))

theorem w021784 : v949032 (push (Sum.map id Sum.inl) (T₀.v276697 D.node)) (v003468 (D := D) T₀ fun _ => True) := by
  refine v949032.trans (T := v003468 T₀ fun q => q.isLeft)
    (v949032.sub' w946033 fun z => by rw [w141507, push, w988113]; rfl) ?_
  refine w497049 (Equiv.refl _) (fun _ => rfl) ?_
  rintro (v | a | j)
  · exact Loc.w787579 id fun _ _ _ => rfl
  · exact Loc.w787579 id fun _ _ _ => by simp [w790459]
  · exact Loc.v078602 (fun _ _ => 1) (fun (x : Z₀ × W₀) ι => (ι, x.2)) fun h _ x => by
      simpa [w790459] using (w532218 (h.2.1 (v253188 D (.inr j))) fun _ => 1).symm

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem w977922 (hD : Function.Surjective D.node) (h0 : T₀ ≠ 0) : T₀.v276697 D.node ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨ξ, hξ⟩ := Function.ne_iff.1 hw
  refine Function.ne_iff.2 ⟨fun p => match p with
    | .inl v => ξ v
    | .inr a => (z (D.node a), w (D.node a)), ?_⟩
  rw [w988113, Fintype.sum_eq_single z fun z' hz' => ?_, Fintype.sum_eq_single w fun w' hw' => ?_]
  · simpa using hξ
  · exact mul_eq_zero_of_left (w689352 fun k => hw' (funext (hD.forall.2 fun a => (congrArg Prod.snd (k a)).symm))) _
  · exact sum_eq_zero fun _ _ => mul_eq_zero_of_left
      (w689352 fun k => hz' (funext (hD.forall.2 fun a => (congrArg Prod.fst (k a)).symm))) _

variable (t : w771790 D Z W) (T : w889322 B Z W V X)

def w468274 : ∀ p, (∀ v, X v) × w932335 t → w933840 X (fun _ : Q D => w630910 t × v426013 t) p → ℚ
  | .inl v, h, x => v777704 (x = h.1 v)
  | .inr q, h, x => w238639 t (w579790 univ q) q (w519636 t q h.2) x.1 x.2

def v089970 : (∀ p, w933840 X (fun _ : Q D => w630910 t × v426013 t) p) → ℚ := v840495 (fun h => w044568 t T h.2.1 h.1) (w468274 t)

def w922785 : ∀ p, w933840 X t.w430632 p → w933840 X (fun _ : Q D => w630910 t × v426013 t) p
  | .inl _, x => x
  | .inr (.inl _), x => ((x, Classical.arbitrary _), Classical.arbitrary _)
  | .inr (.inr (.inl j)), x => (Classical.arbitrary _, Function.update (Classical.arbitrary (v426013 t)) j x)
  | .inr (.inr (.inr _)), x => ((Classical.arbitrary _, x), Classical.arbitrary _)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem w413687 (a : D.A) (l l' : t.w084172) (m : t.w806956) (o : v426013 t) :
    w238639 t (w579790 univ (.inl a)) (.inl a) (l, m) (l', m) o = v777704 (D.w263723 a = none → l' = l) := by
  cases h : D.w263723 a with
  | none => rw [w991290 t (by simp [w579790, w345442, h])]; simp
  | some i => rw [w546648 t ⟨i, mem_univ i, h⟩]; simp [post]

theorem w844210 (x : ∀ p, w933840 X t.w430632 p) : t.w088085 T x = v089970 t T fun p => w922785 t p (x p) := by
  rw [v089970, v840495, Fintype.sum_prod_type, Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_,
    Fintype.sum_prod_type, w771790.w088085]
  · refine sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_eq_single (fun j => x (.inr (.inr (.inr j)))) fun m hm => ?_]
    · simp only [Fintype.prod_sum_type, w468274, w922785, w413687, w546648 t (w107285.2 (mem_univ _)),
        w991290 t w948332, w781523, post, w519636, Function.update_self, prod_const_one, w841908, w044568]
      split_ifs with hx
      · rw [w147641 hx]
        ring
      · rw [w689352 hx]
        ring
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hm
      refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inr (.inr (.inr j)))) ?_)
      exact (w991290 t w948332 ..).trans (w689352 fun k => hj (congrArg Prod.snd k).symm)
  · obtain ⟨v, w573381⟩ := Function.ne_iff.1 hξ
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (w689352 w573381.symm))

theorem w788655 : v949032 (t.w088085 T) (v089970 t T) := v949032.sub' (w922785 t) (w844210 t T)

end w357961.v174784.w891550

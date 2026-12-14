module

public import P.M38654

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w357961
universe u

namespace w924590
variable {R : Type} [CommRing R] (M : w924590.{u} R) {ι : Type} [Fintype ι]

theorem w168318 (A A' B B' : M.tov747052.Sub ι) : M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (M.w668624 _ (A' ⊔ B) _).trans (add_le_add (M.w650781 _ _ _) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact M.w650781 _ _ _

theorem w989939 (A A' B B' : M.tov747052.Sub ι) : M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (M.w668624 _ (A' ⊓ B) _).trans (add_le_add (M.w800780 _ _ _) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact M.w800780 _ _ _

theorem v287395 {A A' B B' : M.tov747052.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (M.w473026 hA B).trans (M.w895721 A' hB)

theorem w823500 {P P' Q X : M.tov747052.Sub ι} (hX : X ≤ P ⊔ Q) (hP : P' ≤ P) :
    M.rel X P' ≤ M.rel P P' + M.rel ((X ⊔ P') ⊓ Q) P' := by
  have w512847 : X ⊔ P' ≤ P ⊔ Q := sup_le hX (hP.trans le_sup_left)
  refine (M.w473026 le_sup_left P').trans
    ((M.w668624 (X ⊔ P') ((X ⊔ P') ⊓ (P' ⊔ Q)) P').trans (add_le_add ?_ ?_))
  · rw [M.w961613]
    exact (M.w473026 w512847 _).trans (M.w650781 _ _ _)
  · rw [inf_comm, sup_inf_assoc_of_le Q le_sup_right, M.w190774, inf_comm]

theorem w582005 {P : ℝ → M.tov747052.Sub ι} (hP : Antitone P) {s t : ℝ} (hst : s < t)
    (hfin : M.rel (P s) (P t) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ u v, s ≤ u ∧ u < v ∧ v ≤ t ∧ M.rel (P u) (P v) ≤ ε := by
  by_contra! hcon
  set p : ℕ → ℝ := fun n => t - (t - s) / (n + 1) with hp
  have hmono : StrictMono p := strictMono_nat_of_lt_succ fun n => by
    simp only [hp]
    gcongr
    linarith
  have hp0 : p 0 = s := by simp [hp]
  have hs : ∀ n, s ≤ p n := fun n => hp0 ▸ hmono.monotone n.zero_le
  have ht : ∀ n, p n ≤ t := fun n => sub_le_self _ (div_nonneg (by linarith) (by positivity))
  have hsum : ∀ n : ℕ, n * ε ≤ M.rel (P s) (P (p n)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn := hmono n.lt_succ_self
      rw [M.rel_add (hP hn.le) (hP (hs n)), Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (hcon _ _ (hs n) hn (ht _)).le
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' hfin
  exact hn.not_ge ((hsum n).trans (M.w895721 _ (hP (ht n))))

def w623087 {α : Type} (l : Filter α) (A B : α → M.tov747052.Sub ι) : Prop :=
  Tendsto (fun x => M.rel (A x) (B x)) l (𝓝 0)

namespace w623087
variable {M} {α : Type} {l : Filter α} {A A' B B' C : α → M.tov747052.Sub ι}

theorem w848808 {f : α → ℝ≥0∞} (hf : Tendsto f l (𝓝 0)) (h : ∀ᶠ x in l, M.rel (A x) (B x) ≤ f x) :
    M.w623087 l A B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf (.of_forall fun _ => zero_le) h

theorem v558824 (h : ∀ᶠ x in l, A x ≤ B x) : M.w623087 l A B :=
  w848808 tendsto_const_nhds (h.mono fun _ hx => (M.w644840 hx).le)

theorem trans (h : M.w623087 l A B) (h' : M.w623087 l B C) : M.w623087 l A C :=
  w848808 (by simpa using Tendsto.add h h') (.of_forall fun _ => M.w668624 _ _ _)

theorem mono (h : M.w623087 l A' B') (hA : ∀ᶠ x in l, A x ≤ A' x) (hB : ∀ᶠ x in l, B' x ≤ B x) : M.w623087 l A B :=
  ((v558824 hA).trans h).trans (v558824 hB)

theorem v479243 (h : M.w623087 l A A') (h' : M.w623087 l B B') : M.w623087 l (fun x => A x ⊔ B x) fun x => A' x ⊔ B' x :=
  w848808 (by simpa using Tendsto.add h h') (.of_forall fun _ => M.w168318 _ _ _ _)

theorem v467638 (h : M.w623087 l A A') (h' : M.w623087 l B B') : M.w623087 l (fun x => A x ⊓ B x) fun x => A' x ⊓ B' x :=
  w848808 (by simpa using Tendsto.add h h') (.of_forall fun _ => M.w989939 _ _ _ _)

theorem v281426 (h : M.w623087 l A C) (h' : M.w623087 l B C) : M.w623087 l (fun x => A x ⊔ B x) C := by
  simpa only [sup_idem] using h.v479243 h'

theorem v617940 (h : M.w623087 l A B) (h' : M.w623087 l A C) : M.w623087 l A fun x => B x ⊓ C x := by
  simpa only [inf_idem] using h.v467638 h'

theorem w557168 {J : Type*} {s : Finset J} {F : J → α → M.tov747052.Sub ι} (h : ∀ j ∈ s, M.w623087 l (F j) C) :
    M.w623087 l (fun x => s.sup fun j => F j x) C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact v558824 (.of_forall fun _ => bot_le)
  | insert j s _ ih =>
    simpa only [Finset.sup_insert] using
      (h j (Finset.mem_insert_self j s)).v281426 (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem w235040 {J : Type*} {s : Finset J} {F : J → α → M.tov747052.Sub ι} (h : ∀ j ∈ s, M.w623087 l A (F j)) :
    M.w623087 l A fun x => s.inf fun j => F j x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact v558824 (.of_forall fun _ => le_top)
  | insert j s _ ih =>
    simpa only [Finset.inf_insert] using
      (h j (Finset.mem_insert_self j s)).v617940 (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem w146734 [l.NeBot] {X Y : M.tov747052.Sub ι} (h : M.w623087 l (fun _ => X) fun _ => Y) : M.rel X Y = 0 :=
  tendsto_nhds_unique tendsto_const_nhds h
end w623087
end w924590

namespace w961244
variable {R : Type} [CommRing R] (M : w961244.{u} R) {ι : Type} [Fintype ι] {A B : M.tov747052.Sub ι}

theorem w190289 (h : ∀ ε > (0 : ℝ≥0∞), M.rel A B ≤ ε) : A ≤ B :=
  M.strict (le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense h))

theorem w105734 {α : Type} {l : Filter α} [l.NeBot] (h : M.tow924590.w623087 l (fun _ => A) fun _ => B) : A ≤ B :=
  M.strict h.w146734
end w961244

end w357961

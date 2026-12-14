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

theorem w168318 (A A' B B' : M.tov747052.Sub ι) :
    M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' :=
  (M.w668624 _ (A' ⊔ B) _).trans <| add_le_add (M.w650781 A A' B) <| by
    simpa only [sup_comm A'] using M.w650781 B B' A'

theorem w989939 (A A' B B' : M.tov747052.Sub ι) :
    M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' :=
  (M.w668624 _ (A' ⊓ B) _).trans <| add_le_add (M.w800780 A A' B) <| by
    simpa only [inf_comm A'] using M.w800780 B B' A'

theorem v287395 {A A' B B' : M.tov747052.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (M.w473026 hA B).trans (M.w895721 A' hB)

theorem w823500 {P P' Q X : M.tov747052.Sub ι} (hX : X ≤ P ⊔ Q) (hP : P' ≤ P) :
    M.rel X P' ≤ M.rel P P' + M.rel ((X ⊔ P') ⊓ Q) P' := by
  have h : X ⊓ ((X ⊔ P') ⊓ Q ⊔ P') = X ⊓ (P' ⊔ Q) := by
    rw [inf_sup_assoc_of_le _ le_sup_right, ← inf_assoc, inf_sup_self, sup_comm]
  rw [← M.w899563 ((X ⊔ P') ⊓ Q) P']
  exact (M.w668624 _ _ _).trans <| add_le_add ((M.v518576 h).trans_le <|
    (M.w473026 hX _).trans (M.w650781 P P' Q)) le_rfl

theorem w582005 {P : ℝ → M.tov747052.Sub ι} (hP : Antitone P) {s t : ℝ} (hst : s < t)
    (hfin : M.rel (P s) (P t) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ u v, s ≤ u ∧ u < v ∧ v ≤ t ∧ M.rel (P u) (P v) ≤ ε := by
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' hfin
  by_contra! hcon
  have w143865 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at hn))
  set d := (t - s) / n
  have hd : 0 < d := div_pos (sub_pos.2 hst) w143865
  have hnd : n * d = t - s := mul_div_cancel₀ _ w143865.ne'
  have key : ∀ k : ℕ, k ≤ n → k * ε ≤ M.rel (P s) (P (s + k * d)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : ((k : ℝ) + 1) * d ≤ n * d := by gcongr; exact_mod_cast hk
      have h2 : s ≤ s + k * d := le_add_of_nonneg_right (by positivity)
      push_cast
      rw [M.rel_add (hP (by linarith)) (hP h2), add_mul, one_mul]
      exact add_le_add (ih (by omega)) (hcon _ _ h2 (by linarith) (by linarith)).le
  exact not_le.2 hn (by simpa [hnd] using key n le_rfl)

def w623087 {α : Type} (l : Filter α) (A B : α → M.tov747052.Sub ι) : Prop :=
  Tendsto (fun x => M.rel (A x) (B x)) l (𝓝 0)

namespace w623087
variable {M} {α : Type} {l : Filter α} {A A' B B' C : α → M.tov747052.Sub ι}

theorem w848808 {f : α → ℝ≥0∞} (hf : Tendsto f l (𝓝 0))
    (h : ∀ᶠ x in l, M.rel (A x) (B x) ≤ f x) : M.w623087 l A B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
    (.of_forall fun _ => zero_le) h

theorem v558824 (h : ∀ᶠ x in l, A x ≤ B x) : M.w623087 l A B :=
  w848808 tendsto_const_nhds (h.mono fun _ hx => (M.w644840 hx).le)

theorem trans (h : M.w623087 l A B) (h' : M.w623087 l B C) : M.w623087 l A C :=
  w848808 (by simpa using h.add h') (.of_forall fun _ => M.w668624 _ _ _)

theorem mono (h : M.w623087 l A' B') (hA : ∀ᶠ x in l, A x ≤ A' x) (hB : ∀ᶠ x in l, B' x ≤ B x) :
    M.w623087 l A B :=
  w848808 h ((hA.and hB).mono fun _ hx => M.v287395 hx.1 hx.2)

theorem v479243 (h : M.w623087 l A A') (h' : M.w623087 l B B') :
    M.w623087 l (fun x => A x ⊔ B x) fun x => A' x ⊔ B' x :=
  w848808 (by simpa using h.add h') (.of_forall fun _ => M.w168318 _ _ _ _)

theorem v467638 (h : M.w623087 l A A') (h' : M.w623087 l B B') :
    M.w623087 l (fun x => A x ⊓ B x) fun x => A' x ⊓ B' x :=
  w848808 (by simpa using h.add h') (.of_forall fun _ => M.w989939 _ _ _ _)

theorem v281426 (h : M.w623087 l A C) (h' : M.w623087 l B C) : M.w623087 l (fun x => A x ⊔ B x) C := by
  simpa only [sup_idem] using w623087.v479243 h h'

theorem v617940 (h : M.w623087 l A B) (h' : M.w623087 l A C) : M.w623087 l A fun x => B x ⊓ C x := by
  simpa only [inf_idem] using w623087.v467638 h h'

theorem w557168 {J : Type*} {s : Finset J} {F : J → α → M.tov747052.Sub ι}
    (h : ∀ j ∈ s, M.w623087 l (F j) C) : M.w623087 l (fun x => s.sup fun j => F j x) C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact v558824 (.of_forall fun _ => by simp)
  | insert j s hj ih => simpa using (h j (by simp)).v281426 (ih fun i hi => h i (by simp [hi]))

theorem w235040 {J : Type*} {s : Finset J} {F : J → α → M.tov747052.Sub ι}
    (h : ∀ j ∈ s, M.w623087 l A (F j)) : M.w623087 l A fun x => s.inf fun j => F j x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact v558824 (.of_forall fun _ => by simp)
  | insert j s hj ih => simpa using (h j (by simp)).v617940 (ih fun i hi => h i (by simp [hi]))

theorem w146734 [l.NeBot] {X Y : M.tov747052.Sub ι} (h : M.w623087 l (fun _ => X) fun _ => Y) :
    M.rel X Y = 0 :=
  tendsto_const_nhds_iff.mp h
end w623087
end w924590

namespace w961244
variable {R : Type} [CommRing R] (M : w961244.{u} R) {ι : Type} [Fintype ι] {A B : M.tov747052.Sub ι}

theorem w190289 (h : ∀ ε > (0 : ℝ≥0∞), M.rel A B ≤ ε) : A ≤ B :=
  M.strict (nonpos_iff_eq_zero.1 (le_of_forall_gt_imp_ge_of_dense h))

theorem w105734 {α : Type} {l : Filter α} [l.NeBot]
    (h : M.tow924590.w623087 l (fun _ => A) fun _ => B) : A ≤ B :=
  M.strict (w924590.w623087.w146734 h)
end w961244

end w357961

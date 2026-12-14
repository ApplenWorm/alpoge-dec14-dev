import P.M33554

noncomputable section

namespace w439130.w618655.w445758

open V.w052580 w824234 Encodable

variable {α : Type} [Primcodable α]

theorem w137021 {R S : α → (ℕ → ℂ) → Prop} (h : v750849 R) (e : ∀ a x, S a x ↔ R a x) :
    v750849 S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem w722170 {R S : α → (ℕ → ℂ) → Prop} (h : v310521 R) (e : ∀ a x, S a x ↔ R a x) :
    v310521 S :=
  ⟨w137021 h.1 e, w137021 h.2 fun a x => not_congr (e a x)⟩

theorem v665726 (T : v483322) {φ : α → (ℕ → ℂ) → ℂ} (h : v425721 φ) : v310521 fun a x => φ a x = 0 :=
  w722170 (T.term.eq h (T.term.int (f := fun _ : α => (0 : ℤ)) (Computable.const 0)))
    fun a x => by simp

theorem w719949 (T : v483322) {c : α → v107705} (hc : Computable c) : v425721 fun a x => (c a).val x :=
  T.term.val (φ := fun p x => x p.2) hc (T.term.var Computable.snd)

theorem w727303 (T : v483322) {c : α → v107705} (hc : Computable c) :
    v425721 fun a (z : ℕ → ℂ) => (c a).val fun i => z (i + 1) :=
  T.term.val (φ := fun p z => z (p.2 + 1)) hc (T.term.var (Computable.succ.comp Computable.snd))

theorem w158991 (z : ℕ → ℂ) : v189870 (z 0) (fun i => z (i + 1)) = z := funext fun i => by cases i <;> rfl

theorem w684237 (T : v483322) {B : α → (ℕ → ℂ) → Prop} (h : v750849 B) :
    v750849 fun a x => ∃ t, B a (v189870 t x) := by
  have w573381 : Computable fun q : α × ℕ => if q.2 = 0 then 1 else 2 * (q.2 - 1) :=
    (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.const 0)) (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))).to_comp
  have h1 := T.w773799.comp h Computable.id w573381
  have h2 : v750849 fun a (z : ℕ → ℂ) => B a (v189870 (z (2 * 0 + 1)) fun i => z (2 * i)) := by
    refine w137021 h1 fun a z => ?_
    have e : (v189870 (z (2 * 0 + 1)) fun i => z (2 * i)) = fun i => z (if i = 0 then 1 else 2 * (i - 1)) := by
      funext i
      cases i with
      | zero => show z (2 * 0 + 1) = _; simp
      | succ n => show z (2 * n) = _; simp
    rw [e]
    exact Iff.rfl
  exact w137021 (T.w773799.ex (R := fun a x y => B a (v189870 (y 0) x)) h2) fun a x =>
    ⟨fun ⟨t, ht⟩ => ⟨fun _ => t, ht⟩, fun ⟨y, hy⟩ => ⟨y 0, hy⟩⟩

@[reducible] def w351376 (b : List v107705 × v107705) (x : ℕ → ℂ) : Prop :=
  (∃ t, b.2.val (v189870 t x) ≠ 0) ∧ ((∀ t, v922859 b.1 (v189870 t x) → b.2.val (v189870 t x) = 0) ∨
    ∀ t, ¬v922859 b.1 (v189870 t x) → b.2.val (v189870 t x) = 0)

theorem w157300 (T : v483322) (hC : v794786) :
    v750849 fun (b : List v107705 × v107705) x => w351376 b x := by
  have w800729 : v750849 fun (b : List v107705 × v107705) (u : ℕ → ℂ) => v922859 b.1 u :=
    ⟨fun b => b.1, Computable.fst, fun _ _ => Iff.rfl⟩
  have w713276 : v750849 fun (b : List v107705 × v107705) (u : ℕ → ℂ) => ¬b.2.val u = 0 :=
    (v665726 T (w719949 T Computable.snd)).2
  have d1 := w684237 T w713276
  have d2 := hC _ _ (w684237 T (T.w773799.and w800729 w713276))
  have d3 := hC _ _ (w684237 T (T.w773799.and (hC _ _ w800729) w713276))
  refine w137021 (T.w773799.and d1 (T.w773799.or d2 d3)) fun b x => ?_
  simp only [w351376, ne_eq, not_exists, not_and, not_not]

end w439130.w618655.w445758

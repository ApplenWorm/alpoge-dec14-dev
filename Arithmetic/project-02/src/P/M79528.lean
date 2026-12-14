module
public import Mathlib

@[expose] public section

noncomputable section
namespace w387988.w430892.w320174

private theorem w729389 {α : Type*} {f : α → α} (hf : Function.Injective f)
    {S : Set α} (hS : S.Finite) (w428092 : Set.MapsTo f S S) {a : α} (ha : a ∈ S) :
    ∃ j : ℕ, j ≠ 0 ∧ f^[j] a = a := by
  obtain ⟨i, j, hij, h⟩ := hS.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => f^[n] a)
    (fun n => w428092.iterate n ha)
  refine ⟨j - i, by omega, hf.iterate i ?_⟩
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hij.le]
  exact h.symm

private theorem w014887 {α : Type*} [DecidableEq α] (f : α → α) (T : Finset α)
    (hT : ∀ x ∈ T, ∃ j : ℕ, j ≠ 0 ∧ f^[j] x = x) : ∃ J : ℕ, J ≠ 0 ∧ ∀ x ∈ T, f^[J] x = x := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a T _ ih =>
    obtain ⟨j, hj, w110581⟩ := hT a (Finset.mem_insert_self a T)
    obtain ⟨J, w513829, w918564⟩ := ih (fun x hx => hT x (Finset.mem_insert_of_mem hx))
    refine ⟨j * J, mul_ne_zero hj w513829, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Function.IsPeriodicPt.mul_const (f := f) w110581 J
    · exact Function.IsPeriodicPt.const_mul (f := f) (w918564 x hx) j

private theorem v150802 {L : Type*} [Field L] (s : L ≃+* L) (n : ℕ) :
    (⇑s)^[n] = ⇑((s : L →+* L) ^ n) := by
  rw [RingHom.coe_pow]; rfl

private def w780162 {L : Type*} [Field L] (s : L ≃+* L) : Subfield L where
  carrier := {c | ∃ J : ℕ, J ≠ 0 ∧ (⇑s)^[J] c = c}
  zero_mem' := ⟨1, one_ne_zero, map_zero s⟩
  one_mem' := ⟨1, one_ne_zero, map_one s⟩
  add_mem' := by
    rintro c d ⟨i, hi, hc⟩ ⟨j, hj, hd⟩
    have h1 : (⇑s)^[i * j] c = c := Function.IsPeriodicPt.mul_const (f := ⇑s) hc j
    have h2 : (⇑s)^[i * j] d = d := Function.IsPeriodicPt.const_mul (f := ⇑s) hd i
    refine ⟨i * j, mul_ne_zero hi hj, ?_⟩
    simp only [v150802] at h1 h2 ⊢
    rw [map_add, h1, h2]
  mul_mem' := by
    rintro c d ⟨i, hi, hc⟩ ⟨j, hj, hd⟩
    have h1 : (⇑s)^[i * j] c = c := Function.IsPeriodicPt.mul_const (f := ⇑s) hc j
    have h2 : (⇑s)^[i * j] d = d := Function.IsPeriodicPt.const_mul (f := ⇑s) hd i
    refine ⟨i * j, mul_ne_zero hi hj, ?_⟩
    simp only [v150802] at h1 h2 ⊢
    rw [map_mul, h1, h2]
  neg_mem' := by
    rintro c ⟨i, hi, hc⟩
    refine ⟨i, hi, ?_⟩
    simp only [v150802] at hc ⊢
    rw [map_neg, hc]
  inv_mem' := by
    rintro c ⟨i, hi, hc⟩
    refine ⟨i, hi, ?_⟩
    simp only [v150802] at hc ⊢
    rw [map_inv₀, hc]

private theorem w776528 {L : Type*} [Field L] (s : L ≃+* L) (c : L) :
    c ∈ w780162 s ↔ ∃ J : ℕ, J ≠ 0 ∧ (⇑s)^[J] c = c := Iff.rfl

private theorem w065291 {L : Type*} [Field L] (s : L ≃+* L) (q : Polynomial L)
    (hq : q ≠ 0) (hcoeff : ∀ n, ∃ j : ℕ, j ≠ 0 ∧ (⇑s)^[j] (q.coeff n) = q.coeff n) {z : L}
    (hz : q.IsRoot z) : ∃ j : ℕ, j ≠ 0 ∧ (⇑s)^[j] z = z := by
  classical
  obtain ⟨J, w513829, w941490⟩ := w014887 (⇑s) (q.support.image q.coeff)
    (fun c hc => by obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hc; exact hcoeff n)
  have hqt : q.map ((s : L →+* L) ^ J) = q := by
    ext n
    rw [Polynomial.coeff_map]
    by_cases hn : n ∈ q.support
    · rw [← v150802]; exact w941490 _ (Finset.mem_image_of_mem _ hn)
    · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
  have hmaps : Set.MapsTo ((s : L →+* L) ^ J) (q.roots.toFinset : Set L) (q.roots.toFinset : Set L) := by
    intro x hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot.def] at hx ⊢
    rw [← hqt, Polynomial.eval_map, Polynomial.eval₂_at_apply, hx, map_zero]
  obtain ⟨m, hm, w172296⟩ := w729389 (RingHom.injective _) (Finset.finite_toSet _) hmaps
    (a := z) (by simpa [Polynomial.mem_roots hq] using hz)
  refine ⟨J * m, mul_ne_zero w513829 hm, ?_⟩
  rw [Function.iterate_mul, v150802]
  exact w172296

theorem w046038 {E L : Type} [Field E] [Field L] [Algebra E L] (σ : E ≃+* E)
    (hσ : ∀ a, ∃ j : ℕ, j ≠ 0 ∧ σ^[j] a = a) (s : L ≃+* L)
    (hs : ∀ a, s (algebraMap E L a) = algebraMap E L (σ a)) (Y : Finset L) {j : ℕ} (hj : j ≠ 0)
    (hY : ∀ y ∈ Y, s^[j] y = y) (Z : Finset L)
    (w512847 : ∀ z ∈ Z, IsAlgebraic (IntermediateField.adjoin E (Y : Set L)) z) :
    ∃ J : ℕ, J ≠ 0 ∧ ∀ z ∈ Z, s^[J] z = z := by
  classical
  have w600809 : Function.Semiconj (algebraMap E L) σ s := fun x => (hs x).symm
  let K : IntermediateField E L := (w780162 s).toIntermediateField (fun a => by
    obtain ⟨i, hi, ha⟩ := hσ a
    refine (w776528 s _).mpr ⟨i, hi, ?_⟩
    rw [← w600809.iterate_right i a, ha])
  have w379302 : IntermediateField.adjoin E (Y : Set L) ≤ K :=
    IntermediateField.adjoin_le_iff.mpr (fun y hy => (w776528 s y).mpr ⟨j, hj, hY y hy⟩)
  refine w014887 _ Z (fun z hz => ?_)
  obtain ⟨p, hp0, hpz⟩ := w512847 z hz
  refine w065291 s (p.map (algebraMap _ L))
    (Polynomial.map_ne_zero hp0) (fun n => ?_) ?_
  · rw [Polynomial.coeff_map]
    exact (w776528 s _).mp (w379302 (p.coeff n).2)
  · rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hpz

theorem w053317 {k E : Type} [Field k] [Field E] [Algebra k E] [Algebra.IsAlgebraic k E]
    (σ : E ≃ₐ[k] E) (a : E) : ∃ j : ℕ, j ≠ 0 ∧ σ^[j] a = a := by
  have ha : IsIntegral k a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  refine w729389 σ.injective ((minpoly k a).rootSet_finite E) ?_ ?_
  · intro x hx
    rw [Polynomial.mem_rootSet] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rw [show σ x = (σ : E →ₐ[k] E) x from rfl, Polynomial.aeval_algHom_apply, hx.2, map_zero]
  · rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero ha, minpoly.aeval k a⟩

end w387988.w430892.w320174

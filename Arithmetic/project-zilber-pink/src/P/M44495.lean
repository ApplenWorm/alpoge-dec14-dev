module

public import P.M50867
public import P.M59972
public import P.M24918

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field.w648287
open w357961 w357961.w080701 w883580.Field w004462

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem w543527 (P Q : w131897 → Prop) : v780494 (fun ω => P ω ∨ Q ω) ≤ v780494 P + v780494 Q := by
  have h := w370327 (fun (i : Bool) ω => if i then P ω else Q ω)
  have e : (fun ω => ∃ i : Bool, (if i then P ω else Q ω)) = fun ω => P ω ∨ Q ω := by
    funext ω
    apply propext
    constructor
    · rintro ⟨i, hi⟩
      cases i
      · exact Or.inr (by simpa using hi)
      · exact Or.inl (by simpa using hi)
    · rintro (h | h)
      · exact ⟨true, by simpa using h⟩
      · exact ⟨false, by simpa using h⟩
  rw [e] at h
  simpa [Fintype.sum_bool, add_comm] using h

theorem w857547 {n : ℕ} [NeZero n] {E : w131897 → w778835 D n} (hE : w369767 E) (j : D) :
    w369767 (fun ω => E ω j) :=
  w369767.comp hE (w904530 (Pi.evalAddMonoidHom (fun _ : D => ZMod n) j) fun z => ⟨fun _ => z, rfl⟩)

theorem w100549 (b : Module.Basis D ℤ O) {q w166199 : ℕ} [NeZero q] [NeZero w166199] {z : ZMod q}
    {u : ZMod w166199} {s : ℤ} {B : ℕ} (hs : s.natAbs ≤ B) (h1 : B ≤ u.val) (h2 : u.val + B < w166199)
    (h3 : z.val + w166199 < q) :
    ((z + ((u.val : ℤ) : ZMod q) - (s : ZMod q)).val : ℤ) = (z.val : ℤ) + ((u - (s : ZMod w166199)).val : ℤ) := by
  have hs1 : -(B : ℤ) ≤ s := by omega
  have w344415 : s ≤ (B : ℤ) := by omega
  have w094317 : u - (s : ZMod w166199) = (((u.val : ℤ) - s : ℤ) : ZMod w166199) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have w417174 : z + ((u.val : ℤ) : ZMod q) - (s : ZMod q) = (((z.val : ℤ) + ((u.val : ℤ) - s) : ℤ) : ZMod q) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  have w908310 : ((w166199 : ℕ) : ℤ) > 0 := by exact_mod_cast NeZero.pos w166199
  rw [w094317, w417174, ZMod.val_intCast, ZMod.val_intCast]
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]

theorem w910103 (b : Module.Basis D ℤ O) {q w166199 : ℕ} [NeZero q] [NeZero w166199]
    {Z X : w131897 → w778835 D q} {U : w131897 → w778835 D w166199} {t : w131897 → O} (w512847 : w369767 Z) (hU : w369767 U)
    (hX : ∀ ω, X ω = Z ω + w909024 b q (w136914 b (U ω)) - w909024 b q (t ω)) {B : ℕ}
    (hB : ∀ ω, w154501 b (t ω) ≤ B) :
    v780494 (fun ω => w136914 b (X ω) ≠ w136914 b (Z ω) + w136914 b (U ω - w909024 b w166199 (t ω))) ≤
      (Fintype.card D : ℝ) * (2 * (B : ℝ) / w166199 + (w166199 : ℝ) / q) := by
  classical
  set A : D → w131897 → Prop := fun j ω =>
    (U ω j).val < B ∨ (w166199 ≤ (U ω j).val + B ∨ q ≤ (Z ω j).val + w166199) with hA
  have hsub : ∀ ω, w136914 b (X ω) ≠ w136914 b (Z ω) + w136914 b (U ω - w909024 b w166199 (t ω)) → ∃ j, A j ω := by
    intro ω w373821
    by_contra hc
    push_neg at hc
    apply w373821
    apply b.repr.injective
    ext j
    obtain ⟨g1, g2, w731638⟩ : B ≤ (U ω j).val ∧ (U ω j).val + B < w166199 ∧ (Z ω j).val + w166199 < q := by
      have := hc j
      simp only [hA, not_or, not_lt, not_le] at this
      exact ⟨this.1, this.2.1, this.2.2⟩
    have hs : (b.repr (t ω) j).natAbs ≤ B :=
      le_trans (Finset.le_sup (f := fun j => (b.repr (t ω) j).natAbs) (Finset.mem_univ j)) (hB ω)
    rw [map_add, Finsupp.add_apply, w577046 b, w577046 b, w577046 b, hX ω]
    have key := w100549 b (z := Z ω j) hs g1 g2 w731638
    simpa [w909024, w577046 b, Pi.sub_apply, Pi.add_apply] using key
  have w721131 : ∀ j, v780494 (A j) ≤ 2 * (B : ℝ) / w166199 + (w166199 : ℝ) / q := by
    intro j
    have a1 := w883580.w961856.w173672 (w857547 hU j) B
    have a2 := w883580.w961856.w112160 (w857547 hU j) B
    have a3 := w883580.w961856.w112160 (w857547 w512847 j) w166199
    have w802905 := w543527 (fun ω => (U ω j).val < B) (fun ω => w166199 ≤ (U ω j).val + B ∨ q ≤ (Z ω j).val + w166199)
    have w538570 := w543527 (fun ω => w166199 ≤ (U ω j).val + B) (fun ω => q ≤ (Z ω j).val + w166199)
    have e : (2 * (B : ℝ) / w166199) = (B : ℝ) / w166199 + (B : ℝ) / w166199 := by ring
    rw [e]
    exact w802905.trans (by linarith)
  calc v780494 (fun ω => w136914 b (X ω) ≠ w136914 b (Z ω) + w136914 b (U ω - w909024 b w166199 (t ω)))
      ≤ v780494 (fun ω => ∃ j, A j ω) := w357961.w080701.v724198.w344807 hsub
    _ ≤ ∑ j, v780494 (A j) := w370327 A
    _ ≤ ∑ _j : D, (2 * (B : ℝ) / w166199 + (w166199 : ℝ) / q) := Finset.sum_le_sum fun j _ => w721131 j
    _ = (Fintype.card D : ℝ) * (2 * (B : ℝ) / w166199 + (w166199 : ℝ) / q) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end w883580.Field.w648287

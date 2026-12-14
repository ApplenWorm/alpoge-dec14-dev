module
public import P.M15964

public section

namespace w439130.w611278.v100749

open MvPolynomial w768258

variable {ι B : Type*} [CommRing B]

private lemma w714107 {κ : Type*} {s : Finset κ}
    {g : κ → w529999 ι B} {a : ι → ℤ} (ha : a ∈ (∑ l ∈ s, g l).coeff.support) :
    ∃ l ∈ s, a ∈ (g l).coeff.support := by
  classical
  rw [AddMonoidAlgebra.coeff_sum] at ha
  simpa using Finsupp.support_finsetSum ha

private lemma w234857 {p : MvPolynomial ι B}
    {a : ι → ℤ} (ha : a ∈ (w663971 ι B p).coeff.support) :
    ∃ e ∈ p.support, w277173 ι e = a := by
  classical
  simpa [w663971] using Finsupp.mapDomain_support ha

private lemma w824320 {p : MvPolynomial ι B} {f : w529999 ι B}
    {a : ι → ℤ} (ha : a ∈ (w663971 ι B p * f).coeff.support) :
    ∃ e ∈ p.support, ∃ b ∈ f.coeff.support, w277173 ι e + b = a := by
  classical
  obtain ⟨c, hc, b, hb, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset _ _ ha)
  obtain ⟨e, he, rfl⟩ := w234857 hc
  exact ⟨e, he, b, hb, rfl⟩

private lemma w581396 {J : Finset ι} (p : MvPolynomial ι B) {f : w529999 ι B}
    (hf : w964890 J f) : w964890 J (w663971 ι B p * f) := by
  intro a ha i hi
  obtain ⟨e, -, b, hb, rfl⟩ := w824320 ha
  exact add_nonneg (Int.natCast_nonneg (e i)) (hf b hb i hi)

private lemma w244212 [Fintype ι] {p : MvPolynomial ι B} {n : ℕ}
    (hp : p.IsHomogeneous n) {f : w529999 ι B} {d : ℤ} (hf : w257541 d f) :
    w257541 (n + d) (w663971 ι B p * f) := by
  intro a ha
  obtain ⟨e, he, b, hb, rfl⟩ := w824320 ha
  have hn : ∑ i, e i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.1 he)
  simp only [Pi.add_apply, Finset.sum_add_distrib, hf b hb, ← hn]
  simp [w277173]

namespace w768258

variable (C : w768258 ι B)

private lemma w367134 (j : ℕ) (c : Finset ι → Fin (C.rank (j + 1)) → w529999 ι B)
    (J : Finset ι) (k : Fin (C.rank j)) :
    C.w617093 j c J k = ∑ l, w663971 ι B (C.diff j k l) * c J l := by
  simp [w617093, Matrix.mulVec, dotProduct]

end w768258

theorem w351670 : w263774 := by
  intro ι B _ _ _ C j n m c
  refine ⟨fun hc => ⟨fun J w513829 => hc.card_eq J fun h0 => w513829 ?_, fun J k => ?_⟩, fun hc J k => ?_⟩
  · simp [w617093, h0]
  · intro a ha i hi
    rw [C.w367134] at ha
    obtain ⟨l, -, hl⟩ := w714107 ha
    exact w581396 _ (hc.w658189 J l) a hl i hi
  · intro a ha
    rw [C.w367134] at ha
    obtain ⟨l, -, hl⟩ := w714107 ha
    by_cases h0 : C.diff j k l = 0
    · simp [h0] at hl
    obtain ⟨d, hd, hh⟩ := C.homogeneous j k l h0
    have := w244212 hh (hc J l) a hl
    simp only [w768258.v387757] at this ⊢
    omega

end w439130.w611278.v100749

module
public import P.M03344

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.v734797
open MvPolynomial w351061 w439130.V.w618655
open Fintype (card)

namespace w000508

theorem w903527 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ} {P : MvPolynomial σ ℤ}
    (h : v992012 g P) : v992012 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

theorem w519713 {σ τ F : Type} [CommRing F] (P : Polynomial (MvPolynomial σ ℤ)) (ρ : σ → τ)
    (v : τ → F) :
    (P.map (rename ρ).toRingHom).map (aeval v).toRingHom = P.map (aeval (v ∘ ρ)).toRingHom := by
  rw [Polynomial.map_map]
  congr 1
  exact RingHom.ext fun q => by
    change aeval v (rename ρ q) = aeval (v ∘ ρ) q
    rw [aeval_rename]

theorem w791955 {γ ι : Type} : Function.Injective (w323767 : γ ⊕ Option ι → (γ ⊕ Unit) ⊕ ι) := by
  rintro (a | _ | a) (b | _ | b) h <;> simp_all [w323767]

def w561489 {γ ι : Type} (l : ι) : (γ ⊕ Unit) ⊕ {i // i ≠ l} → γ ⊕ ι :=
  Sum.elim (Sum.elim Sum.inl fun _ => Sum.inr l) fun i => Sum.inr i.1

theorem w897061 {γ ι : Type} (l : ι) : Function.Injective (w561489 (γ := γ) l) := by
  rintro ((a | _) | ⟨a, ha⟩) ((b | _) | ⟨b, hb⟩) h <;> simp only [w561489, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq] at h ⊢
  · exact h
  · exact hb h.symm
  · exact ha h
  · exact Subtype.ext h

def w836350 {γ ι F : Type} [Field F] (E : ℕ) (c : γ → F) (y : ι → AlgebraicClosure F) (n : ι → ℕ)
    (P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (l : ι) : Prop :=
  y l = n l ∨ ((P l).natDegree ≤ E ∧ (∀ k, v992012 E ((P l).coeff k)) ∧
    (P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom ≠ 0 ∧
    Polynomial.aeval (y l) ((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom) = 0)

theorem v537254 (w424931 : w510944) (m : ℕ) : ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F]
    [CharZero F] (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → F) (S : Finset ι), S.card = m →
    card ι ≤ M → (∀ i, v992012 g (Y i)) → w439130.v734797.w721449 Y (algebraMap F (AlgebraicClosure F) ∘ c) →
    ∃ (y : ι → AlgebraicClosure F) (n : ι → ℕ) (P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
      (∀ i, aeval (Sum.elim (algebraMap F _ ∘ c) y) (Y i) = 0) ∧
      ∀ l, n l ≤ w439130.v734797.w429958 M g ∧ (l ∈ S → w836350 (w439130.v734797.w429958 M g) c y n P l) := by
  induction m with
  | zero =>
    intro γ ι κ F _ _ _ _ _ M g Y c S hS _ _ w050337
    obtain ⟨y, hy⟩ := w050337
    refine ⟨y, 0, 0, hy, fun l => ⟨Nat.zero_le _, fun hl => ?_⟩⟩
    simp [Finset.card_eq_zero.mp hS] at hl
  | succ m ih =>
    intro γ ι κ F _ _ _ _ _ M g Y c S hS hM hY w050337
    classical
    obtain ⟨l, hl⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    have hS' : (S.erase l).card = m := by rw [Finset.card_erase_of_mem hl, hS]; rfl
    set φ := Equiv.optionSubtypeNe l
    set Y' : κ → MvPolynomial (γ ⊕ Option {i // i ≠ l}) ℤ := fun k => rename (Sum.map id φ.symm) (Y k) with hY'
    have hinj : Function.Injective (Sum.map id φ.symm : γ ⊕ ι → _) :=
      Sum.map_injective.mpr ⟨Function.injective_id, φ.symm.injective⟩
    have hM' : card (Option {i // i ≠ l}) ≤ M := by rw [Fintype.card_congr φ]; exact hM
    have w504124 : ∀ k, v992012 g (Y' k) := fun k => w903527 hinj (hY k)
    have hcomp : ∀ w : ι → AlgebraicClosure F,
        Sum.elim (algebraMap F _ ∘ c) (w ∘ φ) ∘ Sum.map id φ.symm = Sum.elim (algebraMap F _ ∘ c) w := by
      intro w; funext x; rcases x with j | i <;> simp
    rcases w424931 γ {i // i ≠ l} κ F M g Y' c hM' w504124 with ⟨t, ht, w453231⟩ | ⟨Q, w308868, hQb, w307765, w513898⟩
    ·
      set S'' : Finset {i // i ≠ l} := (S.erase l).subtype (· ≠ l)
      have hS'' : S''.card = m := by
        rw [Finset.card_subtype, Finset.filter_true_of_mem fun i hi => Finset.ne_of_mem_erase hi, hS']
      obtain ⟨y', n', P', hy', h'⟩ := ih (γ ⊕ Unit) {i // i ≠ l} κ F M g (fun k => rename w323767 (Y' k))
        (Sum.elim c fun _ => (t : F)) S'' hS'' ((Fintype.card_subtype_le _).trans hM)
        (fun k => w903527 w791955 (w504124 k)) w453231
      set ρ : (γ ⊕ Unit) ⊕ {i // i ≠ l} → γ ⊕ ι := w561489 l
      have hρ : Function.Injective ρ := w897061 l
      let y : ι → AlgebraicClosure F := fun i => if h : i = l then (t : AlgebraicClosure F) else y' ⟨i, h⟩
      let n : ι → ℕ := fun i => if h : i = l then t else n' ⟨i, h⟩
      let P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ) :=
        fun i => if h : i = l then 0 else (P' ⟨i, h⟩).map (rename ρ).toRingHom
      have w990265 : (Sum.elim (algebraMap F _ ∘ Sum.elim c fun _ => (t : F)) y' ∘ w323767) ∘ Sum.map id φ.symm =
          Sum.elim (algebraMap F _ ∘ c) y := by
        funext x
        rcases x with j | i
        · simp [w323767]
        · by_cases hi : i = l
          · subst hi; simp [φ, w323767, y]
          · simp [φ, w323767, y, hi, Equiv.optionSubtypeNe_symm_of_ne hi]
      have w573381 : (Sum.elim c fun i => (n i : F)) ∘ ρ = Sum.elim (Sum.elim c fun _ => (t : F)) fun i => (n' i : F) := by
        funext x
        rcases x with (j | _) | ⟨j, hj⟩
        · simp [ρ, w561489]
        · simp [ρ, w561489, n]
        · simp [ρ, w561489, n, hj]
      refine ⟨y, n, P, fun k => ?_, fun i => ⟨?_, fun hiS => ?_⟩⟩
      · have := hy' k
        rwa [hY', aeval_rename, aeval_rename, w990265] at this
      · by_cases hi : i = l
        · simpa [n, hi] using ht
        · simpa [n, hi] using (h' ⟨i, hi⟩).1
      · by_cases hi : i = l
        · left; simp [y, n, hi]
        · have hmem : (⟨i, hi⟩ : {i // i ≠ l}) ∈ S'' := Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨hi, hiS⟩)
          rcases (h' ⟨i, hi⟩).2 hmem with h1 | ⟨hd, hb, h0, hr⟩
          · left; simpa [y, n, hi] using h1
          · right
            simp only [y, P, hi, ↓reduceDIte]
            rw [w519713, w573381]
            refine ⟨Polynomial.natDegree_map_le.trans hd, fun k => ?_, h0, hr⟩
            rw [Polynomial.coeff_map]
            exact w903527 hρ (hb k)
    · obtain ⟨y, n, P, hy, h⟩ := ih γ ι κ F M g Y c (S.erase l) hS' hM hY w050337
      refine ⟨y, n, fun i => if i = l then Q.map (rename Sum.inl).toRingHom else P i, hy, fun i => ⟨(h i).1, ?_⟩⟩
      intro hi
      by_cases w425870 : i = l
      · subst w425870
        have w107972 : (Q.map (rename Sum.inl).toRingHom).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom =
            Q.map (aeval c).toRingHom := by
          rw [w519713]; rfl
        right
        simp only [↓reduceIte, w107972]
        refine ⟨Polynomial.natDegree_map_le.trans w308868, fun k => ?_, w307765, ?_⟩
        · rw [Polynomial.coeff_map]; exact w903527 Sum.inl_injective (hQb k)
        · have := w513898 (y ∘ φ) fun k => by
            rw [hY', aeval_rename, hcomp]; exact hy k
          simpa [φ] using this
      · have := (h i).2 (Finset.mem_erase.mpr ⟨w425870, hi⟩)
        simpa only [w836350, w425870, ↓reduceIte] using this

end w000508

theorem w761015 : w000508 := by
  intro w424931 γ ι κ F _ _ _ _ _ M g Y c hM hY w050337
  obtain ⟨y, n, P, hy, h⟩ := w000508.v537254 w424931 _ γ ι κ F M g Y c Finset.univ rfl hM hY w050337
  exact ⟨y, n, P, hy, fun l => ⟨(h l).1, (h l).2 (Finset.mem_univ l)⟩⟩

end w439130.v262029.w988133.v645707.v734797

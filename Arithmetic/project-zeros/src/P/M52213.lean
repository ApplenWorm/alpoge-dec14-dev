module

public import P.M09698
public import P.M94651
public import P.M30734
public import P.M61418
public import P.M31879
public import P.M70893
public import P.M12605
public import P.M74183
public import P.M89781

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w763861

open w883580 w357961 w357961.w080701 w903466

private theorem w637215 {w : w883580.w178017} {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]
    {ι : Γ → G} (hι : Function.Injective ι) {θ : ℝ≥0} {y : w889322 w Γ} {δ : ℝ}
    (h : Le (fun (A : G) (x : Γ) => A + ι x) (w889322.w780036 θ) y δ) {I : Finset v642603} (E : w131897 → Γ)
    (hE : w369767 E) (w653040 : (w036615.v114596 I).Is E) :
    dist (y.Y E ⊞₂ θ • w457746 w.A.tow058570 I)
      (w831599 E (y.Y E ⊞₂ θ • w457746 w.A.tow058570 I)) ≤ 4 * δ := by
  obtain ⟨A, J, hIJ, hA, w662867⟩ := w945056 G I
  have w751268 : DependsOn E (I : Set v642603) := w063112.w963161 w653040
  have w752971 : DependsOn A (J : Set v642603) := w063112.w963161 w662867
  have w129952 : w369767 (v908891 E A) := w250976.2 ⟨hE, hA, w188743 w751268 w752971 hIJ⟩
  let f : Γ × G → Γ × G := fun p => (p.1, p.2 + ι p.1)
  have hf : Function.Bijective f := by
    refine ⟨fun p q hpq => ?_, fun q => ⟨(q.1, q.2 - ι q.1), by simp [f]⟩⟩
    simp only [f, Prod.mk.injEq] at hpq
    obtain ⟨h1, h2⟩ := hpq
    rw [h1] at h2
    exact Prod.ext h1 (add_right_cancel h2)
  have w461040 : w369767 (f ∘ v908891 E A) := w352282.w879404 w129952 hf
  have w578199 : DependsOn (v908891 E A) ((I ∪ J : Finset v642603) : Set v642603) := by
    intro x x' hxx
    have h1 : E x = E x' := w751268 fun i hi => hxx i (by simp [hi])
    have h2 : A x = A x' := w752971 fun i hi => hxx i (by simp [hi])
    simp [v908891, h1, h2]
  have w071616 : DependsOn (f ∘ v908891 E A) ((I ∪ J : Finset v642603) : Set v642603) := by
    intro x x' hxx
    simp only [Function.comp_apply]
    rw [w578199 hxx]
  obtain ⟨ς, w772462, w706611⟩ := conj w578199 w071616 (w063112.w664926 w129952 w461040)
  have w837588 : w205776 ς E = E := by
    funext ω
    exact congrArg Prod.fst (congrFun w706611 ω)
  have w761197 : w205776 ς A = fun ω => A ω + ι (E ω) := by
    funext ω
    exact congrArg Prod.snd (congrFun w706611 ω)
  have w120795 : w369767 (fun o => (A o, E o)) :=
    w250976.2 ⟨hA, hE, w188743 w752971 w751268 hIJ.symm⟩
  have w649543 := h.2 A E w120795
  have w573381 : ς • ((w889322.w780036 θ).Y A ⊞₂ y.Y E) =
      (w889322.w780036 θ).Y (fun o => A o + ι (E o)) ⊞₂ y.Y E := by
    rw [w497732, (w889322.w780036 θ).eqv ς A hA, y.eqv ς E hE, w837588, w761197]
  have hdist : dist (ς • ((w889322.w780036 θ).Y A ⊞₂ y.Y E)) ((w889322.w780036 θ).Y A ⊞₂ y.Y E) ≤ δ := by
    rw [w573381, dist_comm]
    exact w649543
  have w327984 : w964890 I (y.Y E) := v050344.w658189 (y.fix E hE) w751268
  have w190356 : v050344 A (w851296 w.A.tow058570 A) := by
    have := (w889322.w780036 (w := w) (Γ := G) 1).fix A hA
    simpa [w889322.w780036] using this
  have w047278 : (w036615.v114596 (I ∪ J)).w662836 (y.Y E) := by
    show w964890 (I ∪ J) ((1 : w328301)⁻¹ • y.Y E)
    rw [inv_one, one_smul]
    exact w327984.mono Finset.subset_union_left
  have w134562 : (w036615.v114596 (I ∪ J)).w662836 (w851296 w.A.tow058570 A) := by
    show w964890 (I ∪ J) ((1 : w328301)⁻¹ • w851296 w.A.tow058570 A)
    rw [inv_one, one_smul]
    exact (v050344.w658189 w190356 w752971).mono Finset.subset_union_right
  have hneg : w457746 w.A.tow058570 I = w851296 w.A.tow058570 A ⊞₂ w457746 w.A.tow058570 (I ∪ J) :=
    w352282.v893965.w841144 ⟨hA, w662867⟩ hIJ
  have hu0 : y.Y E ⊞₂ θ • w457746 w.A.tow058570 I =
      ((w889322.w780036 θ).Y A ⊞₂ y.Y E) ⊞₂ θ • w457746 w.A.tow058570 (I ∪ J) := by
    have key := w352282.w099452 w047278 w134562 θ
    simp only [w036615.v480196, w036615.v114596, one_smul] at key
    rw [hneg, key, w661912 (y.Y E)]
    rfl
  have w399197 : dist (ς • (y.Y E ⊞₂ θ • w457746 w.A.tow058570 I)) (y.Y E ⊞₂ θ • w457746 w.A.tow058570 I) ≤ δ := by
    rw [hu0, w497732, smul_comm ς θ, w114564.w337849 w772462]
    calc _ ≤ dist (ς • ((w889322.w780036 θ).Y A ⊞₂ y.Y E)) ((w889322.w780036 θ).Y A ⊞₂ y.Y E) +
          dist (θ • w457746 w.A.tow058570 (I ∪ J)) (θ • w457746 w.A.tow058570 (I ∪ J)) := w933315 _ _ _ _
      _ ≤ δ := by rw [dist_self, add_zero]; exact hdist
  have w372514 : w964890 I (y.Y E ⊞₂ θ • w457746 w.A.tow058570 I) :=
    (w070183 I).1.box _ w327984 _ ((w070183 I).1.smul θ _ (w114564.w732726 I))
  exact v477383.w392287 hIJ w653040 hA w752971 hι w772462 w837588 w761197 w372514 w399197

theorem w916699 {w : w883580.w178017} {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]
    {ι : Γ → G} (hι : Function.Injective ι) {θ : ℝ≥0} {y : w889322 w Γ} {δ : ℝ}
    (h : Le (fun (A : G) (x : Γ) => A + ι x) (w889322.w780036 θ) y δ) (X : w131897 → Γ) (hX : w369767 X) :
    ∃ B : w036615, B.Is X ∧
      dist (y.Y X ⊞₂ θ • B.v480196 w.A.tow058570) (w831599 X (y.Y X ⊞₂ θ • B.v480196 w.A.tow058570)) ≤ 4 * δ := by
  have : Nonempty Γ := ⟨X (fun _ => 0)⟩
  obtain ⟨B₀, hB₀⟩ := w368836.w763413 hX
  obtain ⟨E, I, -, hE, w653040⟩ := w945056 Γ (∅ : Finset v642603)
  obtain ⟨g, w711106, -⟩ := w063112.w078015 hB₀ w653040 hX hE
  subst w711106
  refine ⟨w036615.move g (w036615.v114596 I), w063112.w745077 w653040 g, ?_⟩
  have hneg : (w036615.move g (w036615.v114596 I)).v480196 w.A.tow058570 = g • w457746 w.A.tow058570 I := by
    simp [w036615.v480196, w036615.move, w036615.v114596]
  rw [hneg, ← y.eqv g E hE, ← smul_comm g θ, ← w497732, ← w622988, _root_.dist_smul]
  exact w637215 hι h E hE w653040

end w920300.Filter.w763861

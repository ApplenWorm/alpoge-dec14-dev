module

public import P.M13121
public import P.M13521
public import P.M52599
public import P.M94378
public import P.M54249
public import P.M52609
public import P.M23301
public import P.M70864
public import P.M44414
public import P.M03106
public import P.M30268

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w894803.w329015

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w502244.w151795 w920300.w402820

theorem w893491 {w : w883580.w178017} {ι : Type} (s : Finset ι) (u u' : ι → w.A.M.F) :
    dist (w381257 s u) (w381257 s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)

theorem w307822 {w : w883580.w178017} {Pl w776805 : Type} [Fintype Pl] [Fintype w776805] {K : Set w.A.M.F}
    (hK : w062227 K) (x : Pl → w.A.M.F) (y : w776805 → w.A.M.F) (hx : ∀ π, x π ∈ K) (hy : ∀ i, y i ∈ K) :
    w381257 Finset.univ (Sum.elim x y) = w381257 Finset.univ x ⊞₂ w381257 Finset.univ y := by
  have hxK : w381257 Finset.univ x ∈ K := w883580.w517659 hK _ fun π _ => hx π
  have w275887 : w381257 Finset.univ y ∈ K := w883580.w517659 hK _ fun i _ => hy i
  have h2 := w441121 ![w381257 Finset.univ x, w381257 Finset.univ y]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h2
  rw [← h2]
  refine hK.w159539 (fun β _ => ?_) (fun k _ => ?_) fun z hz => ?_
  · rcases β with π | i
    · exact hx π
    · exact hy i
  · fin_cases k
    · exact hxK
    · exact w275887
  · rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [w368836.w862793 hK hz fun π _ => hx π, w368836.w862793 hK hz fun i _ => hy i]

def w162893 {σ Pl w776805 : Type} (e : w561867 Pl w776805 σ) : Pl ⊕ w776805 → σ :=
  Sum.elim (fun π => e.up π) (fun i => e (Sum.inr i))

theorem w799345 {w : w883580.w178017} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype w776805] {e : w561867 Pl w776805 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.w342685 a Q α)]
    (w468052 : e.w077896 a Q) (J' : ∀ α, w889322 w (ZMod (e.w342685 a Q α))) (w757713 : ∀ π, w889322 w (ZMod (Q (e.lo π))))
    {e₁ : ℝ} (he₁ : 0 ≤ e₁)
    (h : ∀ X : w131897 → Box (e.w342685 a Q), w369767 X → ∀ π,
      dist (((J' (e.up π)).Y (fun o => X o (e.up π)) ⊞₂ (w757713 π).Y (fun o => w208934 e a π (X o))) ⊞₂
          w851296 w.A.tow058570 (fun o => X o (e.up π)))
        (((J' (e.up π)).Y (fun o => X o (e.up π)) ⊞₂ (J' (e.lo π)).Y (fun o => X o (e.lo π))) ⊞₂
          w851296 w.A.tow058570 (fun o => X o (e.up π))) ≤ e₁) :
    w623087 (w062687 1 e.w011110 (w655110 e w468052 J' w757713)) (w062687 1 e.w011110 (w889322.v361912 J')) (Fintype.card Pl * e₁) := by
  classical
  intro X hX
  have hU := (w834876 (E := fun α o => X o α)).mp hX
  have w327966 : ∀ α, w369767 fun o => X o α := hU.1
  have hG : w369767 fun o => v453658 e (e.w342685 a Q) (X o) := w063112.w523873 hX (w026424 e (e.w342685 a Q))
  have hB := (w834876 (E := fun β o => v453658 e (e.w342685 a Q) (X o) β)).mp hG
  set Z : ∀ β, w131897 → w036615 e (e.w342685 a Q) β := fun β o => v453658 e (e.w342685 a Q) (X o) β with w508491
  have w750698 : w380137 Z := hB.2
  have w990120 : ∀ π, w704569 (fun o => X o (e.up π)) (Z (.inl π)) := fun π ω ω' hω =>
    congrFun hω (Sum.inl ((), 0))
  have w401949 : ∀ π, w704569 (fun o => X o (e.lo π)) (Z (.inl π)) := fun π ω ω' hω =>
    congrFun hω (Sum.inl ((), 1))
  have w367129 : ∀ π, w704569 (fun o => w208934 e a π (X o)) (Z (.inl π)) := fun π ω ω' hω => by
    have h1 : X ω (e.up π) = X ω' (e.up π) := w990120 π ω ω' hω
    have h2 : X ω (e.lo π) = X ω' (e.lo π) := w401949 π ω ω' hω
    simp only [w208934, w561867.w146183, h1, h2]
  have fId : ∀ i, w704569 (fun o => X o (e (Sum.inr i))) (Z (.inr i)) := fun i ω ω' hω => hω
  set u : σ → w.A.M.F := fun α => (J' α).Y fun o => X o α with w657862
  set w283160 : Pl → w.A.M.F := fun π => (w757713 π).Y fun o => w208934 e a π (X o) with w590325
  have w186282 : ∀ α, v050344 (fun o => X o α) (u α) := fun α => (J' α).fix _ (w327966 α)
  have hum : ∀ α, (u α).v463997 = 0 := fun α => (J' α).mean _ (w327966 α)
  have w830817 : ∀ π, w369767 fun o => w208934 e a π (X o) := fun π =>
    w723595 (w550591 e w468052 π) X hX
  have w549478 : ∀ π, v050344 (fun o => w208934 e a π (X o)) (w283160 π) := fun π => (w757713 π).fix _ (w830817 π)
  set fr : Pl ⊕ w776805 → w.A.M.F := Sum.elim (fun π => u (e.up π) ⊞₂ w283160 π) (fun i => u (e (Sum.inr i)))
    with w452983
  set pr : Pl ⊕ w776805 → w.A.M.F := Sum.elim (fun π => u (e.up π) ⊞₂ u (e.lo π)) (fun i => u (e (Sum.inr i)))
    with w356283
  have hfr : ∀ β, (fr β).v463997 = 0 ∧ v050344 (Z β) (fr β) := by
    rintro (π | i)
    · exact ⟨(add (v663963 (proj (e.up π)) (w370506 _) (J' (e.up π)))
          (v663963 (w208934 e a π) (w550591 e w468052 π) (w757713 π))).mean X hX,
        (w140289 _).1.box _ ((w186282 _).mono (w990120 π)) _ ((w549478 π).mono (w367129 π))⟩
    · exact ⟨hum _, (w186282 _).mono (fId i)⟩
  have hpr : ∀ β, (pr β).v463997 = 0 ∧ v050344 (Z β) (pr β) := by
    rintro (π | i)
    · exact ⟨(add (v663963 (proj (e.up π)) (w370506 _) (J' (e.up π)))
          (v663963 (proj (e.lo π)) (w370506 _) (J' (e.lo π)))).mean X hX,
        (w140289 _).1.box _ ((w186282 _).mono (w990120 π)) _ ((w186282 _).mono (w401949 π))⟩
    · exact ⟨hum _, (w186282 _).mono (fId i)⟩
  have w761039 : ∀ π, ¬ e.w417928 (e.up π) := by
    rintro π ⟨π', hπ'⟩
    simp [w561867.lo, w561867.up] at hπ'
  have w769077 : ∀ i, ¬ e.w417928 (e (Sum.inr i)) := by
    rintro i ⟨π', hπ'⟩
    simp [w561867.lo] at hπ'
  have w270582 : ∀ π, e.w417928 (e.lo π) := fun π => ⟨π, rfl⟩
  set V : ∀ β, w131897 → ZMod (e.w342685 a Q (w162893 e β)) := fun β o => X o (w162893 e β) with w885043
  have w455506 : ∀ β, Loc (V β) := fun β => hU.2.1 (w162893 e β)
  have w072954 : ∀ β, w704569 (V β) (Z β) := by
    rintro (π | i)
    · exact w990120 π
    · exact fId i
  have w922893 : w380137 V := w380137.w318014 w750698 w072954
  set w146112 : Pl ⊕ w776805 → w.A.M.F := fun β => w851296 w.A.tow058570 (V β) with w954206
  have w164261 : ∀ β, (w146112 β).v463997 = 0 ∧ v050344 (Z β) (w146112 β) := fun β =>
    ⟨w538099 w.A.tow058570 (w455506 β), (w866599 (w455506 β)).mono (w072954 β)⟩
  have w203289 : w851296 w.A.tow058570 (fun o => e.w011110 (X o)) = w851296 w.A.tow058570 (fun o β => V β o) := by
    refine w572385.w148087 (fun ω ω' hω => ?_) (fun ω ω' hω => ?_)
    · funext α
      obtain ⟨x, rfl⟩ := e.surjective α
      rcases x with ⟨π, k⟩ | i
      · obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
        · show e.w011110 (X ω) (e.up π) = e.w011110 (X ω') (e.up π)
          simp only [w561867.w011110, if_neg (w761039 π)]
          exact congrFun hω (Sum.inl π)
        · show e.w011110 (X ω) (e.lo π) = e.w011110 (X ω') (e.lo π)
          simp only [w561867.w011110, if_pos (w270582 π)]
      · show e.w011110 (X ω) (e (Sum.inr i)) = e.w011110 (X ω') (e (Sum.inr i))
        simp only [w561867.w011110, if_neg (w769077 i)]
        exact congrFun hω (Sum.inr i)
    · funext β
      rcases β with π | i
      · show X ω (e.up π) = X ω' (e.up π)
        have h1 := congrFun hω (e.up π)
        simp only [w561867.w011110, if_neg (w761039 π)] at h1
        exact h1
      · show X ω (e (Sum.inr i)) = X ω' (e (Sum.inr i))
        have h1 := congrFun hω (e (Sum.inr i))
        simp only [w561867.w011110, if_neg (w769077 i)] at h1
        exact h1
  have w392273 : w851296 w.A.tow058570 (fun o β => V β o) = w381257 Finset.univ w146112 := (w950493 w.A w922893 w455506).symm
  have hframe : (w655110 e w468052 J' w757713).Y X = w381257 Finset.univ fr := by
    obtain ⟨K, hK, hmem, -⟩ := w525773 w750698 (x := fr) fun β => ⟨w518011 (hfr β).1, (hfr β).2⟩
    rw [w452983, w307822 hK (fun π => u (e.up π) ⊞₂ w283160 π) (fun i => u (e (Sum.inr i)))
      (fun π => hmem (.inl π)) (fun i => hmem (.inr i))]
    show (w974497 _).Y X ⊞₂ (w974497 _).Y X = _
    rw [w101038, w101038]
    rfl
  have w728137 : (w889322.v361912 J').Y X = w381257 Finset.univ pr := by
    obtain ⟨K, hK, hmem, -⟩ := w525773 hU.2 (x := u) fun α => ⟨w518011 (hum α), w186282 α⟩
    show w381257 Finset.univ u = _
    refine hK.w159539 (fun α _ => hmem α) ?_ fun z hz => ?_
    · rintro (π | i) _
      · show u (e.up π) ⊞₂ u (e.lo π) ∈ K
        exact hK.box _ (hmem _) _ (hmem _)
      · exact hmem _
    · rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun π _ => ?_) (Finset.sum_congr rfl fun i _ => rfl)
      rw [Fin.sum_univ_two]
      exact (hK.add _ (hmem _) _ (hmem _) _ hz).symm
  have r1 := (w154686 w750698 hfr w164261).1
  have r2 := (w154686 w750698 hpr w164261).1
  show dist ((w655110 e w468052 J' w757713).Y X ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 (fun o => e.w011110 (X o)))
      ((w889322.v361912 J').Y X ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 (fun o => e.w011110 (X o))) ≤ _
  rw [one_smul, w203289, w392273, hframe, w728137, r1, r2]
  refine (w893491 _ _ _).trans ?_
  rw [Fintype.sum_sum_type]
  calc _ ≤ ∑ w423293 : Pl, e₁ + ∑ _i : w776805, (0 : ℝ) :=
        add_le_add (Finset.sum_le_sum fun π _ => h X hX π)
          (Finset.sum_le_sum fun i _ => (dist_self _).le)
    _ = Fintype.card Pl * e₁ := by simp [Finset.sum_const, Finset.card_univ]

end w920300.w502244.w894803.w329015

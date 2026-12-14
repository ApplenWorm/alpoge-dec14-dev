module
public import P.M13085
public import P.M40612
public import P.M88644

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669.w946554
open MvPolynomial w439130.V.w618655 Fintype

namespace w611995

section w991617
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem w721313 (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  (w951798 σ σ 0 0 0 0).2.2.1 i

private theorem w248387 (hP : v992012 g P) (hQ : v992012 g' Q) : v992012 (g + g') (P * Q) :=
  (w951798 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem w903527 (f : σ → τ) (hP : v992012 g P) : v992012 g (rename f P) :=
  (w951798 σ τ g 0 P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem w418337 (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, v992012 g (f i)) :
    v992012 (g + s.card) (∑ i ∈ s, f i) :=
  ((w951798 σ τ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

private theorem w975226 [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, v992012 g (M i j)) : v992012 (card τ * (g + card τ)) M.det :=
  (w951798 σ τ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

end w991617

variable {𝒞 : Cone} {g : ℕ} (𝓗 : w303889 𝒞 g) {τ : Type}

private def w824052 (a₀ : 𝒞.θ) (c : 𝓗.E) (q : τ × 𝓗.E) :
    MvPolynomial ((𝒞.θ ⊕ 𝒞.η) ⊕ τ × (𝒞.θ ⊕ 𝒞.η)) ℤ :=
  ∑ c', rename Sum.inl (𝓗.R a₀ c q.2 c') * X (Sum.inr (q.1, Sum.inl c'))

private def w976284 (a₀ : 𝒞.θ) {k : ℕ} (col : Fin k → τ × 𝓗.E) (row : Fin k → 𝓗.E) :
    MvPolynomial ((𝒞.θ ⊕ 𝒞.η) ⊕ τ × (𝒞.θ ⊕ 𝒞.η)) ℤ :=
  (Matrix.of fun i j => w824052 𝓗 a₀ (row i) (col j)).det

private theorem w295146 {S : Type} [CommRing S] (a₀ : 𝒞.θ) (x : 𝒞.θ ⊕ 𝒞.η → S)
    (v : τ → 𝒞.θ ⊕ 𝒞.η → S) {k : ℕ} (col : Fin k → τ × 𝓗.E) (row : Fin k → 𝓗.E) :
    aeval (Sum.elim x fun q : τ × (𝒞.θ ⊕ 𝒞.η) => v q.1 q.2) (w976284 𝓗 a₀ col row) =
      w368697 (fun c q => 𝓗.v137121 x a₀ (v q.1) c q.2) col row := by
  rw [w976284, AlgHom.map_det]
  unfold w368697
  congr 1
  ext i j
  simp [w824052, w303889.v137121, aeval_rename]

private theorem w914016 {s : ℕ} (hS : 𝓗.v686540 s) (a₀ : 𝒞.θ) {k : ℕ} (col : Fin k → τ × 𝓗.E)
    (row : Fin k → 𝓗.E) : v992012 (k * (s + 1 + card 𝒞.θ + k)) (w976284 𝓗 a₀ col row) := by
  have hp : ∀ c (q : τ × 𝓗.E), v992012 (s + 1 + card 𝒞.θ) (w824052 𝓗 a₀ c q) := fun c q =>
    w418337 Finset.univ _ fun c' _ =>
      w248387 (w903527 Sum.inl (hS.w382262.2.2.1 a₀ c q.2 c')) (w721313 _)
  have h := w975226 (Matrix.of fun i j => w824052 𝓗 a₀ (row i) (col j)) fun i j => hp (row i) (col j)
  rw [Fintype.card_fin] at h
  exact h

private theorem w759205 {ε κ S : Type} [Fintype ε] [CommRing S] (N : ε → κ → S) {k : ℕ}
    (hk : card ε < k) (col : Fin k → κ) : w368697 N col = 0 := by
  funext row
  have w908846 : ¬ Function.Injective row := fun h => by
    have := Fintype.card_le_of_injective row h
    simp at this
    omega
  obtain ⟨i, j, hij, w713276⟩ := Function.not_injective_iff.mp w908846
  show (Matrix.of fun i j => N (row i) (col j)).det = 0
  exact Matrix.det_zero_of_row_eq w713276 (by funext l; simp [hij])

private theorem w187864 {ε κ S : Type} [CommRing S] [Nontrivial S] (N : ε → κ → S)
    (col : Fin 0 → κ) : w368697 N col ≠ 0 := fun h => by
  have := congrFun h Fin.elim0
  simp [w368697, Matrix.det_isEmpty] at this

end w611995

open w611995 in
public theorem w905142 : w611995 := by
  intro G hG hT s e g 𝒞 𝓗 E _ F _ _ w a₀ T w107538 x v hS w671154 hgen
  classical
  obtain ⟨⟨hL, -⟩, -⟩ := hT
  have w571516 : v074912.w353828 G := hL.1
  have w065240 : v074912.v687292 G := hL.2.2.2.2.2.2.2.1
  have w912555 : v074912.v047363 G := hL.2.2.2.2.2.2.2.2.1
  set w247045 := fun c (q : E.τ × 𝓗.E) => 𝓗.v137121 w a₀ (fun l => w107538 q.1 (w l)) c q.2
  set w237649 := fun c (q : E.τ × 𝓗.E) => 𝓗.v137121 x a₀ (v q.1) c q.2
  let w313887 : ℕ → Prop := fun k => ∃ col : Fin k → E.τ × 𝓗.E, w368697 w247045 col ≠ 0
  set k := Nat.findGreatest w313887 (card 𝓗.E)
  have w029414 : k ≤ card 𝓗.E := Nat.findGreatest_le _
  obtain ⟨col, hcol⟩ : w313887 k := Nat.findGreatest_spec (Nat.zero_le _) ⟨Fin.elim0, w187864 w247045 _⟩
  have hw1 : ∀ col' : Fin (k + 1) → E.τ × 𝓗.E, w368697 w247045 col' = 0 := by
    intro col'
    by_cases h : k + 1 ≤ card 𝓗.E
    · by_contra w713276
      exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) h ⟨col', w713276⟩
    · exact w759205 w247045 (by omega) col'
  have hx1 : ∀ col' : Fin (k + 1) → E.τ × 𝓗.E, w368697 w237649 col' = 0 := by
    intro col'
    funext row
    exact (w295146 𝓗 a₀ x v col' row).symm.trans (hgen.w312409 _
      ((w295146 𝓗 a₀ w (fun t l => w107538 t (w l)) col' row).trans (congrFun (hw1 col') row)))
  obtain ⟨w006798, w383225⟩ := Function.ne_iff.mp hcol
  by_cases hx0 : w368697 w237649 col w006798 = 0
  · left
    have hnum := hS.w849280
    have he1 : e ≤ G e := (hG.v269580 e).le
    have w441559 : e ≤ G^[2] e := hG.w016201 2 e
    have w768201 : G e ≤ G^[2] e := hG.w324033 (i := 1) (by norm_num) le_rfl
    have hz : ∀ l, w854558 (G^[2] e) E.y
        ((Sum.elim w fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => w107538 q.1 (w q.2)) l) := by
      rintro (l | ⟨t, l⟩)
      · exact w211533 w441559 (hgen.w002935.2.2 l)
      · have hc := (w571516 E e (w (.inl a₀)) (w (.inl a₀)) (hgen.w002935.2.2 _) (hgen.w002935.2.2 _)).2.2.2.2.2
        have w887369 : E.w889322 (G e) fun i => w107538 t (E.y i) := by
          refine ⟨hgen.w002935.1.trans he1, hgen.w002935.1.trans he1, fun i => ?_⟩
          show w854558 (G e) E.y (w107538 t (E.y i))
          rw [hgen.dual t i]
          split_ifs
          · simpa using hc 1 (by simp [Nat.one_le_two_pow])
          · simpa using hc 0 (by simp)
        exact w065240 E (G e) (w107538 t) (w l) w887369 (w211533 he1 (hgen.w002935.2.2 l))
    have hcard : card 𝒞.θ ≤ s := by
      have : card 𝒞.θ ≤ card (𝒞.θ ⊕ 𝒞.η) := by simp [Fintype.card_sum]
      omega
    have w619423 : 3 * e + 1 ≤ G e := by
      have h1 := hG.2 e
      have h2 : (e + 2) ^ 2 ≤ (e + 2) ^ (e + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have hsize : k * (s + 1 + card 𝒞.θ + k) ≤ G^[2] e :=
      hG.v904578 (i := 1) (x := k) (y := s + 1 + card 𝒞.θ + k) (by show k ≤ G e; omega)
        (by show s + 1 + card 𝒞.θ + k ≤ G e; omega)
    have hb := w586498 hsize (w914016 𝓗 hS a₀ col w006798)
    have w713276 : aeval (Sum.elim w fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => w107538 q.1 (w q.2)) (w976284 𝓗 a₀ col w006798) ≠ 0 := by
      exact (w295146 𝓗 a₀ w (fun t l => w107538 t (w l)) col w006798).trans_ne w383225
    obtain ⟨H, w152520, w954584, w387121⟩ := w912555 E (G^[2] e) _ (Sum.elim w fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => w107538 q.1 (w q.2))
      (Sum.inl ∘ Sum.inl ∘ T) _
      (funext fun t => congrFun hgen.free t) hz hb w713276
    have w626430 : G (G^[2] e) ≤ G^[9] e := by
      rw [← Function.iterate_succ_apply' G 2 e]
      exact hG.w324033 (by norm_num) le_rfl
    refine ⟨H, w152520, w586498 w626430 w954584, ?_⟩
    have w579418 : aeval (Sum.elim x fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => v q.1 q.2) (w976284 𝓗 a₀ col w006798) = 0 :=
      (w295146 𝓗 a₀ x v col w006798).trans hx0
    have hH := w387121 F (Sum.elim x fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => v q.1 q.2) hgen.w312409 w579418
    simpa only [Function.comp_def, Sum.elim_inl] using hH
  · exact Or.inr ⟨k, col, ⟨hcol, hw1⟩, ⟨fun h => hx0 (congrFun h w006798), hx1⟩⟩

end w439130.w611278.w960669.w946554

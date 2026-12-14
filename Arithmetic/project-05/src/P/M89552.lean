module
public import P.M28577
public import P.M48685

@[expose] public section

noncomputable section
namespace w439130.w329409.w461013
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328 w439130.w056610 w439130.w056610.w752253

private theorem w586498 {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : v992012 g p) :
    v992012 g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w968506 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, w586498 h hb, hz⟩

private theorem w326829 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : w913216 g w x) : w913216 g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, w586498 h ha, w586498 h hb, h0, he⟩

private theorem w496717 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem w890885 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  le_trans (by nlinarith : b ≤ (b + 2) ^ 2) (w496717 hG b)

private theorem w608201 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : 2 * b ≤ G b :=
  le_trans (by nlinarith : 2 * b ≤ (b + 2) ^ 2) (w496717 hG b)

private theorem w972865 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (w890885 hG _)

private def w328027 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) : w198150 where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

theorem w970688 {G G' : ℕ → ℕ} (hL : Lift G G') (w727006 : v074912.v602443 G) (w810432 : w242247 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : w260337 g P T) :
    ∃ t ≤ G' g, ∃ u : Fin t → P.K, (∀ l, w913216 (G' g) P.x (u l)) ∧
      (∃ ι : Fin (2 * (P.M + 1) ^ 2) → Fin t, ∀ l, u (ι l) = w531806 P l) ∧
      ∀ a, w854558 (G (G (G g))) (P.x ∘ T) a → ∃ l, u l = a := by
  classical
  have hG := hL.1
  have hMg : P.M ≤ g := le_trans (Nat.le_add_right _ _) hP.1
  set E := w328027 P T hP.2.1
  have hM : P.M + 1 ≤ G (G (G g)) :=
    ((by omega : P.M + 1 ≤ g + 1).trans (by have := w496717 hG g; nlinarith : g + 1 ≤ G g)).trans
      ((w890885 hG _).trans (w890885 hG _))
  have hn : Fintype.card E.τ ≤ G (G (G g)) := by
    have hT : Function.Injective T := hP.2.1.injective.of_comp
    have := Fintype.card_le_of_injective T hT
    simp only [Fintype.card_fin] at this
    exact (show Fintype.card E.τ = P.n from Fintype.card_fin _).le.trans (this.trans hM)
  obtain ⟨hfin, hcard⟩ := w810432 E _ hn
  set s := hfin.toFinset
  have hs : s.card ≤ G (G (G (G g))) := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard
  have w887369 : E.w889322 (G (G (G g))) P.x :=
    ⟨hn, by simpa using hM, fun l => w968506 ((w890885 hG _).trans ((w890885 hG _).trans (w890885 hG _)))
      (hP.2.2.1 l)⟩
  have h4 : G (G (G (G g))) ≤ G' g := (w972865 hG g (by norm_num : 4 ≤ 99)).trans (hL.2 g)
  have hframe : 2 * (P.M + 1) ^ 2 ≤ G (G (G (G g))) := by
    have h1 : (P.M + 1) ^ 2 ≤ G g := le_trans (Nat.pow_le_pow_left (by omega) 2) (w496717 hG g)
    have h2 : 2 * G g ≤ G (G g) := w608201 hG _
    exact (by omega : 2 * (P.M + 1) ^ 2 ≤ G (G g)).trans ((w890885 hG _).trans (w890885 hG _))
  let u : Fin (2 * (P.M + 1) ^ 2 + s.card) → P.K :=
    Fin.append (w531806 P) fun i => (s.equivFin.symm i).1
  refine ⟨2 * (P.M + 1) ^ 2 + s.card, ?_, u, ?_, ⟨Fin.castAdd _, fun l => Fin.append_left _ _ l⟩, ?_⟩
  · have h5 : 2 * G (G (G (G g))) ≤ G (G (G (G (G g)))) := w608201 hG _
    have w832365 : G (G (G (G (G g)))) ≤ G' g := (w972865 hG g (by norm_num : 5 ≤ 99)).trans (hL.2 g)
    omega
  · intro l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · rw [show u (Fin.castAdd _ i) = w531806 P i from Fin.append_left _ _ i]
      exact w326829 (hframe.trans h4) (w823826 P i)
    · rw [show u (Fin.natAdd _ i) = (s.equivFin.symm i).1 from Fin.append_right _ _ i]
      have hmem : ((s.equivFin.symm i).1) ∈ {f | w854558 (G (G (G g))) E.y f} :=
        hfin.mem_toFinset.mp (s.equivFin.symm i).2
      have hgen : ((s.equivFin.symm i).1) ∈ gen P.x := by
        show _ ∈ IntermediateField.adjoin ℚ (Set.range P.x)
        rw [P.w501751]; exact IntermediateField.mem_top
      exact w326829 h4 (w727006.2.2.2.2.1 E _ (Fin (P.M + 1)) P.x _ w887369 hmem hgen)
  · intro a ha
    have hmem : a ∈ s := hfin.mem_toFinset.mpr ha
    refine ⟨Fin.natAdd _ (s.equivFin ⟨a, hmem⟩), ?_⟩
    rw [show u (Fin.natAdd _ (s.equivFin ⟨a, hmem⟩)) = (s.equivFin.symm (s.equivFin ⟨a, hmem⟩)).1 from
      Fin.append_right _ _ _, Equiv.symm_apply_apply]

end w439130.w329409.w461013

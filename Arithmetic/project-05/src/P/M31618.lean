module
public import P.M57073

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w439130.V.w618655

namespace w932462

private theorem w628063 {E L τ : Type} [CommRing E] [CommRing L] [Algebra E L] {m : ℕ} {e : E}
    (h : w536890 m fun _ : Unit => e) (y : τ → L) : w854558 m y (algebraMap E L e) := by
  obtain ⟨μ, hμ, hb, hz⟩ := h
  refine ⟨rename (fun _ : Unit => (none : Option τ)) μ, fun h => hμ ?_, hb.rename _, ?_⟩
  · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h, map_zero])
  · rw [aeval_rename]
    have : ((fun o : Option τ => o.elim (algebraMap E L e) y) ∘ fun _ : Unit => (none : Option τ)) =
        algebraMap E L ∘ fun _ => e := rfl
    rw [this, aeval_algebraMap_apply, hz, map_zero]

theorem w770658 {G : ℕ → ℕ} (hG : w767388 G) (hT : v483322 G) (hRS : w810085 G) {S : w192698} {g : ℕ} {θ : S.k}
    (hS : S.w534570 g θ) {Ω C : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra C Ω] {P : S.G.v294081 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (Γ : S.w778601 g θ P o ξ C) {s : S.G.v294081 S.E} {w660904 : Fin (S.r + 1) → S.E}
    (hs : s.v753664 w660904) (w336925 : ∀ l, w536890 (G^[4] g) fun _ : Unit => w660904 l) {w737203 : Fin (S.r + 1)}
    {x : Fin (S.r + 1) → Ω} (hx : (P - S.const Ω s).v753664 x) (hxo : x w737203 = 1)
    (R : Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)) (hR : w596923 (G^[2] g) R)
    (w221876 : aeval x R.leadingCoeff ≠ 0) {z : Ω} (hz : R.eval₂ (aeval x).toRingHom z = 0)
    (hzC : IsAlgebraic (gen fun i => algebraMap C Ω (Γ.u i)) z) :
    w854558 (G^[19] g) (fun i => algebraMap C Ω (Γ.u i)) z := by
  classical
  have w775088 : v074912.v801307 G := hT.1.2.1
  set u' : Fin Γ.a → Ω := fun i => algebraMap C Ω (Γ.u i)
  set v : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim u' fun t : Γ.T => ξ t with hv'
  have w573381 : AlgebraicIndependent ℚ v := Γ.basis.1
  have hcard := Γ.card
  have hTcard : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_univ Γ.T
  have hmono : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j hij => hG.w324033 hij le_rfl
  have hg : ∀ i, g ≤ G^[i] g := fun i => hG.w016201 i g
  have w036893 := S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) hs
  obtain ⟨-, w, -, hw, hws⟩ := S.w821454 w775088 (hg 4) hS w573381 Γ.w994966 w036893
    (fun l => (Γ.size l).mono (hg 4)) fun l => by
      simpa using w628063 (L := Ω) (w336925 l) v
  obtain ⟨c, hc, hxw⟩ := hw.w317189 hx
  have hw0 : w w737203 ≠ 0 := by
    intro h0
    have := congrFun hxw w737203
    simp [h0, hxo] at this
  have hxl : ∀ l, x l = w l / w w737203 := by
    intro l
    have h1 := congrFun hxw l
    have h2 := congrFun hxw w737203
    simp only [Pi.smul_apply, smul_eq_mul, hxo] at h1 h2
    rw [h1, eq_div_iff hw0]
    linear_combination (-(w l)) * h2
  have w782627 : 1 ≤ G^[5] g := (by omega : 1 ≤ g).trans (hg 5)
  have hxs : ∀ l, w854558 (G^[6] g) v (x l) := by
    intro l
    have := w192698.w872400 w775088 w573381 w hws (a := X l) (b := X w737203) ((w721313 l).mono w782627)
      ((w721313 w737203).mono w782627) (by simpa using hw0)
    rw [hxl l, show G^[6] g = G (G^[5] g) from Function.iterate_succ_apply' G 5 g]
    simpa using this
  have hcoeff : ∀ k, w854558 (G^[7] g) v (aeval x (R.coeff k)) := by
    intro k
    have := w192698.w872400 w775088 w573381 x hxs ((hR.2 k).mono (hmono 2 6 (by norm_num))) (w002415 _)
      (by simp)
    rw [show G^[7] g = G (G^[6] g) from Function.iterate_succ_apply' G 6 g]
    simpa using this
  let E : w198150 := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := v, indep := w573381 }
  have w889731 : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G^[7] g := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    have := hg 7
    omega
  have w513716 : R.map (aeval x).toRingHom ≠ 0 := by
    intro h0
    apply w221876
    have := congrArg (fun p => Polynomial.coeff p R.natDegree) h0
    simpa [Polynomial.coeff_map] using this
  have hzs : w854558 (G^[8] g) v z := by
    have := hRS E (G^[7] g) (R.map (aeval x).toRingHom) z w889731 w513716
      ((Polynomial.natDegree_map_le).trans (hR.1.trans (hmono 2 7 (by norm_num))))
      (fun i => by simpa [Polynomial.coeff_map] using hcoeff i) (by rw [Polynomial.eval_map]; exact hz)
    rwa [show G^[8] g = G (G^[7] g) from Function.iterate_succ_apply' G 7 g]
  have hui : ∀ i, w854558 (G^[8] g) v (u' i) := by
    intro i
    refine ⟨X none - X (some (Sum.inl i)), sub_ne_zero.2 fun h => by simpa using X_injective h, ?_, by simp [hv']⟩
    have h2 : 2 ≤ G^[8] g := by
      rw [Function.iterate_succ_apply']
      exact ((by omega : 2 ≤ G^[7] g + 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 _)
    exact ((w721313 _).v121055 (w721313 _)).mono h2
  have w578199 := hT.1.2.2.1 E (G^[8] g) (Option (Fin Γ.a)) (fun o => o.elim z u')
    ⟨(w889731.trans (hmono 7 8 (by norm_num))), by
      rw [Fintype.card_option, Fintype.card_fin]
      have := hg 8
      omega, fun o => by
      rcases o with _ | i
      · exact hzs
      · exact hui i⟩
    (fun hind => (AlgebraicIndependent.option_iff.1 hind).2
      (IntermediateField.isAlgebraic_adjoin_iff.1 hzC))
  exact w536890.mono ((show G (G^[8] g) = G^[9] g from (Function.iterate_succ_apply' G 8 g).symm) ▸
    hmono 9 19 (by norm_num)) w578199

end w932462

end w387988.w430892

module
public import P.M64251
public import P.M54666
public import P.M26419
public import P.M22431
public import P.M65463

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w439130.V.w618655 w190676

theorem w924631 : w190676 := by
  intro G G' w513829 hT hN _ g ι τ E Ω _ _ _ _ _ _ _ _ v w hcard w573381 hw
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have w080602 : v074912.v602443 G := hT.1
  obtain ⟨-, w890316, -, -, -, w951566, -, -, -, -, hInt, -⟩ := hT.1
  have hG : w767388 G := w513829.1
  obtain ⟨w747348, w583709, w462446, w810668, w623347, w355749, w331617, w709898, w069654, w976532, w302917, w928704, w603971⟩ := w483221 w513829 g
  have w723505 : ∀ {a b : ℕ}, a ≤ b → G a ≤ G b := fun h => hG.1 h
  have mono : ∀ {a b : ℕ} {x : Ω}, a ≤ b → w854558 a v x → w854558 b v x :=
    fun hab h => w147652.w211533 h hab
  have hι : Fintype.card ι ≤ g := by omega
  have hτ : Fintype.card τ ≤ g := by omega
  have w734758 : AlgebraicIndependent ℚ v := (w588566 v).1 w573381
  let B : w198150 := { K := Ω, τ := τ, y := v, indep := w734758 }
  let c : Empty → Ω := Empty.elim
  have w040590 : ∀ m, g ≤ m → B.w889322 m c := fun m hm => ⟨by simp only [B]; omega, by simp, fun l => l.elim⟩
  have w065106 : ∀ m, g ≤ m → B.w889322 m w := fun m hm => ⟨by simp only [B]; omega, by omega, fun l => mono hm (hw l)⟩
  obtain ⟨r, w046085, w348385, w615181, w863859⟩ := hN B g Empty ι c w (w040590 g le_rfl) (w065106 g le_rfl)
  set y : Fin r → Ω := fun k => ∑ i, (w046085 k i : Ω) * w i
  have hr : r ≤ G g := by simpa using w348385.2.1
  have w879846 : AlgebraicIndependent ℚ y := w583923 w615181
  have w716559 : AlgebraicIndependent E y := (w588566 y).2 w879846
  obtain ⟨ρ, hρ⟩ := w348830 E Ω
  have w477261 : ∀ k, ∃ a : ι → Ω, (∀ j, a j ∈ gen c ∧ w854558 (G (G g)) v (a j)) ∧ y k = ∑ j, a j * w j := by
    intro k
    refine w951566 B (G g) Empty ι c w (y k) (w040590 _ w747348) (w065106 _ w747348) (w348385.2.2 k) ?_
    have e : y k = ∑ i, ((w046085 k i : gen c)) • w i := by
      simp [y, Algebra.smul_def]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  choose a ha hya using w477261
  let ℓ : Fin r → ι → E := fun k j => ρ ⟨a k j, (ha k j).1⟩
  have hℓ : ∀ k, y k = ∑ i, algebraMap E Ω (ℓ k i) * w i := fun k => by
    rw [hya k]
    simp [ℓ, hρ]
  have w978920 : ∀ k i, w854558 (G (G g)) v (algebraMap E Ω (ℓ k i)) := fun k i => by
    simpa [ℓ, hρ] using (ha k i).2
  have w957254 : ∀ p : MvPolynomial (Fin r) (gen c), aeval (R := E) y (MvPolynomial.map ρ p) = aeval y p := by
    intro p
    rw [aeval_def, aeval_def, eval₂_map]
    congr 1
    exact RingHom.ext hρ
  have w236029 : ∀ (W : Polynomial (MvPolynomial (Fin r) (gen c))) (x : Ω),
      (W.map (MvPolynomial.map ρ)).eval₂ (aeval (R := E) y).toRingHom x = W.eval₂ (aeval y).toRingHom x := by
    intro W x
    rw [Polynomial.eval₂_map]
    congr 1
    exact RingHom.ext w957254
  have w633919 : G g ≤ G (G g) := w723505 w747348
  have w319832 : B.w889322 (G (G g)) y := ⟨by simp only [B]; omega, by simp; omega,
    fun k => mono (w723505 w747348) (w348385.2.2 k)⟩
  have hint : ∀ i, ∃ W : Polynomial (MvPolynomial (Fin r) E), W.Monic ∧ W.natDegree ≤ v258190 G g ∧
      W.eval₂ (aeval y).toRingHom (w i) = 0 := by
    intro i
    obtain ⟨W, w939007, w040182, -, w547309⟩ := hInt B (G (G g)) Empty (Fin r) c y (w i) (w040590 _ (w747348.trans (w723505 w747348)))
      w319832 (mono (w747348.trans (w723505 w747348)) (hw i)) (w863859 i)
    exact ⟨W.map (MvPolynomial.map ρ), w939007.map _, Polynomial.natDegree_map_le.trans w040182,
      (w236029 W (w i)).trans w547309⟩
  let u : (ι → ℕ) → Ω := fun t => ∑ i, (t i : Ω) * w i
  have w238354 : ∀ t, IsIntegral (Algebra.adjoin (gen c) (Set.range y)) (u t) := fun t =>
    IsIntegral.sum _ fun i _ => by rw [← nsmul_eq_mul]; exact (w863859 i).nsmul _
  let : Algebra (MvPolynomial (Fin r) E) Ω := (aeval (R := E) y).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin r) E) Ω) :=
    algebraicIndependent_iff_injective_aeval.1 w716559
  have : Module.IsTorsionFree (MvPolynomial (Fin r) E) Ω := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have w269884 : ∀ t, IsIntegral (MvPolynomial (Fin r) E) (u t) := by
    intro t
    obtain ⟨p, hm, hp⟩ := w238354 t
    refine ⟨(p.map w615181.aevalEquiv.symm.toRingHom).map (MvPolynomial.map ρ), (hm.map _).map _, ?_⟩
    rw [show algebraMap (MvPolynomial (Fin r) E) Ω = (aeval (R := E) y).toRingHom from rfl, w236029,
      Polynomial.eval₂_map]
    convert hp
    ext s
    exact congrArg Subtype.val (w615181.aevalEquiv.apply_symm_apply s)
  let P : (ι → ℕ) → Polynomial (MvPolynomial (Fin r) E) := fun t => minpoly (MvPolynomial (Fin r) E) (u t)
  have hP : ∀ t, (P t).Monic ∧ (P t).eval₂ (aeval y).toRingHom (∑ i, (t i : Ω) * w i) = 0 ∧
      ∀ Q : Polynomial (MvPolynomial (Fin r) E), Q.eval₂ (aeval y).toRingHom (∑ i, (t i : Ω) * w i) = 0 →
        P t ∣ Q := fun t =>
    ⟨minpoly.monic (w269884 t), by
      have := minpoly.aeval (MvPolynomial (Fin r) E) (u t)
      rw [Polynomial.aeval_def] at this
      exact this,
      fun Q hQ => minpoly.isIntegrallyClosed_dvd (w269884 t) (by rw [Polynomial.aeval_def]; exact hQ)⟩
  have w046396 : ∀ t : ι → ℕ, (∀ i, t i ≤ v992182 G g) → (v748800 ℓ (P t) t).totalDegree ≤ 2 * w008383 G g ∧
      ∀ β, w536890 (w438239 G g) fun _ : Unit => (v748800 ℓ (P t) t).coeff β := by
    intro t ht
    have w078760 : v992182 G g + 1 + Fintype.card ι ≤ v992182 G g * g + v258190 G g := by
      have h1 : g < G g := by have := hG.2 g; nlinarith [Nat.lt_pow_self (show 1 < g + 2 by omega) (n := g + 2)]
      rcases Nat.eq_zero_or_pos g with h0 | h0
      · subst h0
        have : v992182 G 0 = 1 := by simp [v992182]
        have h2 : G 0 < G (G 0) := by have := hG.2 (G 0); nlinarith [Nat.lt_pow_self (show 1 < G 0 + 2 by omega) (n := G 0 + 2)]
        omega
      · have : v992182 G g ≤ v992182 G g * g := Nat.le_mul_of_pos_right _ h0
        omega
    have hb : v992012 (v992182 G g + 1 + Fintype.card ι) (∑ i, C (t i : ℤ) * X i : MvPolynomial ι ℤ) := by
      have := w082989.w418337 (g := v992182 G g + 1) Finset.univ (fun i => (C (t i : ℤ) * X i : MvPolynomial ι ℤ))
        fun i _ => w082989.w248387 (w461152.w191211 _ (by
          simpa using (ht i).trans (Nat.lt_two_pow_self).le)) (w461152.w721313 i)
      simpa using this
    have hq : w913216 (v992182 G g * g + v258190 G g) w (u t) :=
      ⟨_, 1, w461152.w586498 w078760 hb, w461152.w191211 1 (by simpa using Nat.one_le_two_pow), by simp, by simp [u]⟩
    have hu : w854558 (w131092 G g) v (u t) := (w890316 B _ ι).1 w (u t) (fun l => mono w810668 (hw l)) hq
    have w746783 : B.w889322 (w131092 G g) y := ⟨by simp only [B]; omega, by simp; omega,
      fun k => mono (by omega) (w348385.2.2 k)⟩
    obtain ⟨Q, w544475, w308868, w894379, w307765⟩ := hInt B (w131092 G g) Empty (Fin r) c y (u t) (w040590 _ (by omega)) w746783 hu
      (w238354 t)
    obtain ⟨w513159, hPc, hPs⟩ := w322676 w080602 hG B (σ := Fin r) (m := w601869 G g) (P := P t)
      (Q := Q.map (MvPolynomial.map ρ)) (hP t).1 (w544475.map _) ((hP t).2.2 _ (by rw [w236029]; exact w307765))
      (by simp only [B]; omega) (by simp; omega) (Polynomial.natDegree_map_le.trans w308868)
      (fun k => by rw [Polynomial.coeff_map]; exact (w147652.w955726 _ _).trans (w894379 k).1)
      (fun k α => by rw [Polynomial.coeff_map, MvPolynomial.coeff_map, hρ]; exact (w894379 k).2 α)
    obtain ⟨w795580, w240261⟩ := w406970 w890316 B ℓ (P t) t (m := w008383 G g) (by omega) (by omega)
      (fun i => (ht i).trans w709898) (by omega) (fun k => (hPc k).trans w069654) (fun k i => mono w976532 (w978920 k i)) hPs
    exact ⟨w795580, fun β => w174639 w573381 (w240261 β)⟩
  have hD1 : 1 ≤ v258190 G g := w462446
  have w553015 : v258190 G g ^ Fintype.card ι ≤ v992182 G g := Nat.pow_le_pow_right hD1 hι
  let box : Finset (ι → ℕ) := Fintype.piFinset fun _ => Finset.range (v258190 G g ^ Fintype.card ι + 1)
  have w171581 : ∀ t ∈ box, ∀ i, t i ≤ v992182 G g := fun t ht i =>
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 ht i))).trans w553015
  let d := 2 * w008383 G g
  let w005356 : Finset (ι → ℕ) := Fintype.piFinset fun _ => Finset.range (d + 1)
  let V : Finset E := insert 0 (box.biUnion fun t =>
    w005356.image fun e => (v748800 ℓ (P t) t).coeff (Finsupp.equivFunOnFinite.symm e))
  let s : Finset (MvPolynomial ι E) := box.image fun t => v748800 ℓ (P t) t
  have w732275 : 1 ≤ G' g := by omega
  have w483983 : box.card ≤ (v992182 G g + 1) ^ g := by
    simp only [box, Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hι)
  have w065152 : w005356.card ≤ (2 * w008383 G g + 1) ^ g := by
    simp only [w005356, d, Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ]
    exact Nat.pow_le_pow_right (by omega) hι
  have w194551 : 1 ≤ (2 * w008383 G g + 1) ^ g := Nat.one_le_pow _ _ (by omega)
  refine ⟨V, s, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine (Finset.card_insert_le _ _).trans ?_
    refine le_trans (Nat.add_le_add_right (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ =>
      Finset.card_image_le)) 1) ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul w483983 w065152) 1) w603971
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact w147652.w211533 ⟨X (), X_ne_zero _, w461152.w721313 (), by simp⟩ w732275
    · obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
      exact w147652.w211533 ((w046396 t (w171581 t ht)).2 _) w302917
  · exact Finset.card_image_le.trans (w483983.trans (le_trans (Nat.le_mul_of_pos_right _ w194551) (by omega)))
  · intro q hq
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    refine ⟨(w046396 t (w171581 t ht)).1.trans w928704, fun α => ?_⟩
    by_cases hα : α ∈ (v748800 ℓ (P t) t).support
    · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image.2 ⟨α, ?_, by simp⟩⟩)
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
      exact (Finsupp.le_degree i α).trans ((le_totalDegree hα).trans (w046396 t (w171581 t ht)).1)
    · rw [notMem_support_iff.1 hα]
      exact Finset.mem_insert_self _ _
  · intro L _ _ x
    constructor
    · intro hx
      refine w682857 hℓ hint P hP fun t ht => hx _ (Finset.mem_image_of_mem _ ?_)
      exact Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le (ht i))
    · intro w217862 q hq
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
      refine w217862 _ ?_
      rw [w760866]
      have e : (fun k => ∑ i, algebraMap E Ω (ℓ k i) * w i) = y := funext fun k => (hℓ k).symm
      rw [e]
      exact (hP t).2.1

end w387988.w430892

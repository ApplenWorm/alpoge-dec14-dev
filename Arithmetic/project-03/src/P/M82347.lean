module
public import P.M36190
public import P.M82996

public section

noncomputable section

namespace w439130.w611278.w960669.w827218

open MvPolynomial w439130.V.w618655 w439130.w364882

private lemma w572549 : v992012 1 (X () : MvPolynomial Unit ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  norm_num

theorem w279332 : w612677 := by
  intro G hG hT E g r t x w261015 ht hx hxi M w426712 hM
  classical
  obtain ⟨⟨⟨w571516, w890316, w531083, -, w362630, w951566, -, -, -, -, hInt, -⟩, -⟩, -, -, -, -, w572634⟩ := hT
  have it : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have w180749 : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => w767388.w324033 hG h le_rfl
  have w131021 : ∀ k, g ≤ G^[k] g := fun k => w767388.w016201 hG k g
  have pos : ∀ k, 1 ≤ G^[k + 1] g := fun k => by
    rw [← it]; have := w767388.w188650 hG (G^[k] g); omega
  have hr : r ≤ g := by simpa using w261015.2.1
  have w330480 : ∀ k, E.w889322 (G^[k] g) t := fun k => w198150.w889322.mono' w261015 (w131021 k)
  have hx' : ∀ k, w854558 (G^[k] g) E.y x := fun k => w968506 (w131021 k) hx
  obtain ⟨N, P, w595136, -, hP⟩ := w231377 hG hInt w362630 E (G^[1] g) r t (w330480 1)
    (fun _ : Unit => x) (by simpa using pos 0) (fun _ => hx' 1) fun _ => hxi
  have hm : M.natDegree ≤ G^[10] g := by
    refine (w277588 t M x hM (P ()) (hP ()).1 N w595136.ne' (hP ()).2.2).trans ?_
    have := (hP ()).2.1.1
    rw [← Function.iterate_add_apply] at this
    simpa using this
  have w462571 : ∀ j, j ≤ G^[10] g → w854558 (G^[12] g) E.y (x ^ j) := fun j hj => by
    have hb : v992012 (G^[11] g) ((X () : MvPolynomial Unit ℤ) ^ j) :=
      w175792 (by rw [mul_one]; exact hj.trans (w180749 (by norm_num)))
        (w018077 w572549 j)
    rw [← it]
    refine (w890316 E (G^[11] g) Unit).1 (fun _ => x) _ (fun _ => hx' 11)
      ⟨X () ^ j, 1, hb, ?_, by simp, by simp⟩
    simpa using w961192 (σ := Unit) (g := G^[11] g) 1 (by simp [Nat.one_le_two_pow])
  have w578199 : ∀ z : E.K, w854558 (G^[12] g) E.y z →
      IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range t)) z →
      w854558 (G^[13] g) t z := fun z hz hzi => by
    rw [← it]
    refine w531083 E (G^[12] g) (Option (Fin r)) (fun o => o.elim z t) ⟨(w330480 12).1, ?_, ?_⟩
      (w325191 hzi)
    · simpa using w767388.v707039 hG (hr.trans (w131021 11)) (pos 10)
    · rintro (_ | k)
      · exact hz
      · exact (w330480 12).2.2 k
  let E' : w198150 := { K := E.K, τ := Fin r, y := t, indep := ht }
  have w940158 : Fintype.card E'.τ ≤ G^[13] g := by
    simp only [E', Fintype.card_fin]; exact hr.trans (w131021 13)
  have w896933 : E'.w889322 (G^[13] g) E'.y :=
    ⟨w940158, w940158, fun k => w968506 (pos 12) (w385598 t k)⟩
  have w204265 : E'.w889322 (G^[13] g) fun j : Fin M.natDegree => x ^ (j : ℕ) :=
    ⟨w896933.1, by simpa using hm.trans (w180749 (i := 10) (j := 13) (by norm_num)), fun j =>
      w578199 _ (w462571 j (by have := j.2; omega)) (hxi.pow _)⟩
  have w006910 : M.eval₂ (aeval t).toRingHom x = 0 := (hM M).2 dvd_rfl
  have hmem : ∀ z ∈ IntermediateField.adjoin (gen t) {x},
      z ∈ Submodule.span (gen t) (Set.range fun j : Fin M.natDegree => x ^ (j : ℕ)) :=
    fun z hz => v093863 t M w426712 x w006910 1 one_ne_zero x (by simp) z hz
  obtain ⟨a, p, q, hxa, w057039⟩ := w117881 hG w951566 w362630 E' (G^[13] g) M.natDegree x
    (x ^ M.natDegree) w204265 w896933 (w578199 _ (w462571 M.natDegree hm) (hxi.pow _))
    (hmem _ (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _))
  have ha : ∀ j, a j = -aeval t (M.coeff j) := by
    have h0 := w156756 t M w426712 x hM (fun j => a j + aeval t (M.coeff j))
      (fun j => p j + q j * M.coeff j) q (fun j => (w057039 j).2.2.2.1)
      (fun j => by
        have h := (w057039 j).2.2.2.2
        change aeval t (q j) * a j = aeval t (p j) at h
        rw [map_add, map_mul, ← h]; ring) (by
        simp only [add_mul, Finset.sum_add_distrib]
        rw [← hxa, w460338 t M w426712 x w006910]
        ring)
    exact fun j => eq_neg_of_add_eq_zero_left (h0 j)
  have w406952 : ∀ j : Fin M.natDegree, v992012 (G^[16] g) (M.coeff j) := fun j => by
    have h1 : w854558 (G^[15] g) E'.y (-a j) := by
      rw [← it]; exact (w571516 E' (G^[14] g) (a j) (a j) (by rw [← it]; exact (w057039 j).1)
        (by rw [← it]; exact (w057039 j).1)).2.2.1
    rw [← it]
    refine w572634 E' (G^[15] g) (M.coeff j) (w940158.trans (w180749 (by norm_num))) ?_
    simpa [E', ha] using h1
  refine ⟨hm.trans (w180749 (by norm_num)), fun k => ?_⟩
  rcases lt_trichotomy k M.natDegree with hk | hk | hk
  · exact w175792 (w180749 (by norm_num)) (w406952 ⟨k, hk⟩)
  · rw [hk, w426712.coeff_natDegree]
    exact w961192 1 (Nat.one_le_two_pow)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
    exact ⟨by simp, by simp⟩

end w439130.w611278.w960669.w827218

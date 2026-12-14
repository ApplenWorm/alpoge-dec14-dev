import P.M77504

noncomputable section

open Complex
open scoped ComplexOrder

namespace w675311.w776185.w557516

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : w451715 n V)

theorem w238967 (w : E n) : G.w136914 w = (1 / 2 : ℂ) • (G.i w + (-I) • G.i (I • w)) := by
  rw [w451715.w136914, neg_smul, ← sub_eq_add_neg]

theorem w195091 (j : Fin n) (w : E n) : w833574 j w = w j := rfl
theorem w170962 (ξ : E n →L[ℝ] ℂ) (w : E n) : w391106 ξ w = starRingEnd ℂ (ξ w) := rfl
theorem w554814 (ξ : E n →L[ℝ] ℂ) : w391106 (w391106 ξ) = ξ := by
  apply ContinuousLinearMap.ext
  intro w
  rw [w170962, w170962, Complex.conj_conj]

theorem w952995 (j k : Fin n) : (Pi.single k 1 : E n) j = v231836 j k := by
  rw [Pi.single_apply, v231836]

theorem w506653 (j k : Fin n) : starRingEnd ℂ (v231836 j k) = v231836 j k := by
  unfold v231836
  split_ifs <;> simp

theorem w133764 [FiniteDimensional ℂ V] (hD : w451153) : w661643 G.a G.b G.a' G.b' := by
  have h := (hD n V G).1
  have hI : I * I = -1 := I_mul_I
  refine ⟨fun j k => G.w221971 _ _, fun j k => G.w221971 _ _, fun j k => G.w221971 _ _, fun j k => ?_, fun j k => ?_, fun j k => ?_,
    fun j k => ?_, fun j k => ?_, fun j k => ?_, fun j k => ?_⟩
  · rw [w451715.a', w451715.a', w238967, w238967]
    exact w825115 (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _
  · rw [w451715.a', w451715.b', w238967, w451715.w037855]
    exact w825115 (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _
  · rw [w451715.b', w451715.b', w451715.w037855, w451715.w037855]
    exact w825115 (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _
  · refine (h (w833574 j) (Pi.single k 1)).1.trans ?_
    congr 1
    rw [w195091, w195091, Pi.smul_apply, w952995, smul_eq_mul]
    linear_combination (-(1 / 2 : ℂ) * v231836 j k) * hI
  · refine (h (w833574 j) (Pi.single k 1)).2.1.trans ?_
    rw [← zero_smul ℂ (1 : V →L[ℂ] V)]
    congr 1
    rw [w195091, w195091, Pi.smul_apply, w952995, smul_eq_mul]
    linear_combination ((1 / 2 : ℂ) * v231836 j k) * hI
  · refine (h (w391106 (w833574 j)) (Pi.single k 1)).1.trans ?_
    rw [← zero_smul ℂ (1 : V →L[ℂ] V)]
    congr 1
    rw [w170962, w170962, w195091, w195091, Pi.smul_apply, w952995, smul_eq_mul, map_mul, w506653, conj_I]
    linear_combination ((1 / 2 : ℂ) * v231836 j k) * hI
  · refine (h (w391106 (w833574 j)) (Pi.single k 1)).2.1.trans ?_
    congr 1
    rw [w170962, w170962, w195091, w195091, Pi.smul_apply, w952995, smul_eq_mul, map_mul, w506653, conj_I]
    linear_combination (-(1 / 2 : ℂ) * v231836 j k) * hI

theorem w137013 : G.L 1 = I • ∑ j, G.a j * G.b j := by
  simp [w451715.L, Matrix.one_apply]

theorem w441611 : G.Λ 1 = (-I) • ∑ j, G.b' j * G.a' j := by
  simp [w451715.Λ, Matrix.one_apply]

theorem v131693 (h : w661643 G.a G.b G.a' G.b') : G.T 1 = ∑ k, v594492 G.a G.b G.a' G.b' k := by
  rw [w451715.T, w137013, w441611, smul_sub, smul_smul, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, neg_smul, one_smul,
    w451715.N, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e := h.w518684 k k
  rw [v231836, if_pos rfl, one_smul] at e
  unfold v594492
  linear_combination (norm := noncomm_ring) - e

theorem w790710 {X Y : V →L[ℂ] V} (h : G.w138923 X Y) : G.w138923 Y X := fun u v => by
  rw [← G.w219955, ← h, G.w219955]

theorem w222857 [FiniteDimensional ℂ V] (hP : w580170) (hD : w451153) (j : Fin n) : G.σ 1 * G.a j = G.b' j * G.σ 1 ∧
    G.σ 1 * G.b' j = G.a j * G.σ 1 ∧ G.σ 1 * G.a' j = G.b j * G.σ 1 ∧ G.σ 1 * G.b j = G.a' j * G.σ 1 :=
  (w133764 G hD).w524161 hP j _ (by rw [w451715.σ, v131693 G (w133764 G hD)])

theorem w137491 [FiniteDimensional ℂ V] (hP : w580170) (hD : w451153) (j : Fin n) (u v : V) :
    G.q (G.a j u) (G.σ 1 v) = G.q u (G.σ 1 (G.a' j v)) ∧ G.q (G.a' j u) (G.σ 1 v) = G.q u (G.σ 1 (G.a j v)) ∧
    G.q (G.b j u) (G.σ 1 v) = G.q u (G.σ 1 (G.b' j v)) ∧ G.q (G.b' j u) (G.σ 1 v) = G.q u (G.σ 1 (G.b j v)) := by
  obtain ⟨s1, s2, w624511, w886459⟩ := w222857 G hP hD j
  have w087246 : G.w138923 (G.a j) (G.b j) := fun u v => G.w745872 _ u v
  have w105579 : G.w138923 (G.a' j) (G.b' j) := ((hD n V G).1 0 (Pi.single j 1)).2.2.1
  refine ⟨(w087246 _ _).trans ?_, (w105579 _ _).trans ?_, (w790710 G w087246 _ _).trans ?_, (w790710 G w105579 _ _).trans ?_⟩
  · exact congrArg (fun f : V →L[ℂ] V => G.q u (f v)) w624511.symm
  · exact congrArg (fun f : V →L[ℂ] V => G.q u (f v)) s1.symm
  · exact congrArg (fun f : V →L[ℂ] V => G.q u (f v)) s2.symm
  · exact congrArg (fun f : V →L[ℂ] V => G.q u (f v)) w886459.symm

theorem w585566 [FiniteDimensional ℂ V] (hP : w580170) (hL : w544336) {g : w427199 n} (hg : g.PosDef) : G.σ g G.top = G.top := by
  have h := (hL n V G g hg).2.2.2.2.2.2.1
  have := ((hP (V →L[ℂ] V) n (G.T g)).2.2.2 V
    (AlgHom.ofLinearMap (ContinuousLinearMap.coeLM ℂ) rfl fun _ _ => rfl) 0 G.top (Nat.zero_le n)
      (h.trans (by simp [v272779]))).2
  rw [pow_zero, one_smul] at this
  exact this

theorem w206271 [FiniteDimensional ℂ V] (hP : w580170) (hD : w451153) (hL : w544336) (u : V) (hu : u ≠ 0) :
    0 < (G.q u (G.σ 1 u)).re := by
  have c := w133764 G hD
  have ad := w137491 G hP hD
  refine w459907 (Sum.elim G.a G.b') (Sum.elim G.a' G.b) (fun u => G.q u ∘L G.σ 1) ?_ ?_ ?_ ?_ ?_ ?_ u hu
  · rintro (i | i) (k | k)
    · exact c.w141433 i k
    · exact c.w230757 i k
    · exact (add_comm _ _).trans (c.w230757 k i)
    · exact c.w586645 i k
  · rintro (i | i)
    · exact (c.aa' i i).trans (by rw [v231836, if_pos rfl, one_smul])
    · exact ((add_comm _ _).trans (c.w518684 i i)).trans (by rw [v231836, if_pos rfl, one_smul])
  · rintro (i | i) (k | k) hik
    · exact (c.aa' i k).trans (by rw [v231836, if_neg fun e => hik (congrArg _ e), zero_smul])
    · exact c.w085426 i k
    · exact (add_comm _ _).trans (c.w785741 k i)
    · exact ((add_comm _ _).trans (c.w518684 k i)).trans (by rw [v231836, if_neg fun e => hik (congrArg _ e.symm), zero_smul])
  · rintro (i | i) u v
    · exact (ad i u v).1
    · exact (ad i u v).2.2.2
  · rintro (i | i) u v
    · exact (ad i u v).2.1
    · exact (ad i u v).2.2.1
  · intro u hu h
    obtain ⟨s, rfl⟩ := (hD n V G).2.2.2.2.2.2.2.2.2.2.2.1 u fun j => ⟨h (.inl j), h (.inr j)⟩
    have hs : s ≠ 0 := fun e => hu (by rw [e, zero_smul])
    have w020806 : G.q G.top G.top = 1 := G.w243277
    show 0 < (G.q (s • G.top) (G.σ 1 (s • G.top))).re
    rw [map_smul (G.σ 1), w585566 G hP hL Matrix.PosDef.one, map_smul (G.q (s • G.top)), map_smulₛₗ G.q, ContinuousLinearMap.smul_apply, w020806,
      smul_eq_mul, smul_eq_mul, mul_one, Complex.mul_conj, ofReal_re]
    exact normSq_pos.2 hs

end w675311.w776185.w557516

namespace w675311.w776185
open w557516

theorem w539645 : w580170 → w175199 → w306521 → w451153 → w544336 → w779446 := by
  intro hP w149453 hΓ hD hL n V _ _ _ G g hg
  obtain ⟨sl, c1, c2, -, w512442, w787830, -, -⟩ := hL n V G g hg
  obtain ⟨-, -, A, A', w053395, -, w674330, w399631, dA, eg⟩ := (w149453 n).2.1 g hg
  obtain ⟨w674276, w780643, -, -, w924436, -⟩ := hΓ n V G
  obtain ⟨-, -, -, w807418, w240417, -, -, w278414, -⟩ := hD n V G
  obtain ⟨-, -, w663594, w798098, w186996⟩ := (hL n V G 1 Matrix.PosDef.one).2.2.2.2.2.2.2 A w053395 dA.ne'
  rw [← eg] at w663594 w798098 w186996
  have inv : G.Γ A * G.Γ A' = 1 := by rw [← w780643, w399631, w674276]
  have nN : G.Γ A * G.N = G.N * G.Γ A := by
    have : w473444 n ∘L A = A ∘L w473444 n := ContinuousLinearMap.ext fun y => (w053395 y).symm
    rw [w240417, mul_smul_comm, smul_mul_assoc, (w807418 A _ _ this).1]
  have w905124 : G.T g * G.Γ A = G.Γ A * G.T 1 := by
    simp only [w451715.T, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, nN, w663594, w798098]
  have g1 : w409929 n (G.T 1) := by
    rw [v131693 G (w133764 G hD)]
    exact (w133764 G hD).w779923
  have w779923 : w409929 n (G.T g) := by
    unfold w409929 at g1 ⊢
    have := w245040 w905124 (Lagrange.nodal (Finset.range (n + 1)) (v272779 n))
    rw [g1, mul_zero] at this
    rw [← mul_one (Polynomial.aeval (G.T g) _), ← inv, ← mul_assoc, this, zero_mul]
  refine ⟨w779923, ?_, fun u hu => ?_, w348711 hP sl c1 c2 w779923, ?_⟩
  · refine ((hP _ n (G.T g)).2.1 G.w138923 (G.T g) (fun u v => rfl) (fun u v => ?_) (fun x x' y y' hx hy => ⟨fun u v => ?_, fun u v => ?_⟩)
      fun c x x' hx u v => ?_).2
    · have e1 := w278414 u v
      have e2 : G.q (G.L g u) v = -G.q u (G.L g v) := (w512442 u v).trans (map_neg (G.q u) (G.L g v))
      have w694113 : G.q (G.Λ g u) v = -G.q u (G.Λ g v) := (w787830 u v).trans (map_neg (G.q u) (G.Λ g v))
      show G.q (G.N u + I • (G.L g u - G.Λ g u)) v = G.q u (G.N v + I • (G.L g v - G.Λ g v))
      rw [map_add G.q, map_smulₛₗ G.q, map_sub G.q, map_add (G.q u), map_smul (G.q u), map_sub (G.q u), conj_I,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, e1, e2, w694113,
        smul_eq_mul, smul_eq_mul]
      ring
    · show G.q (x u + y u) v = G.q u (x' v + y' v)
      rw [map_add G.q, map_add (G.q u), ContinuousLinearMap.add_apply, hx, hy]
    · exact (hx (y u) v).trans (hy u (x' v))
    · show G.q ((c : ℂ) • x u) v = G.q u ((c : ℂ) • x' v)
      rw [map_smulₛₗ G.q, map_smul (G.q u), ContinuousLinearMap.smul_apply, conj_ofReal, hx]
  · have w012213 : G.Γ A (G.Γ A' u) = u := congrArg (fun f : V →L[ℂ] V => f u) inv
    have hu' : G.Γ A' u ≠ 0 := fun e => hu (by rw [← w012213, e, map_zero])
    have w410163 : G.Γ A (G.σ 1 (G.Γ A' u)) = G.σ g (G.Γ A (G.Γ A' u)) := congrArg (fun f : V →L[ℂ] V => f (G.Γ A' u)) w186996
    have := w924436 A (G.Γ A' u) (G.σ 1 (G.Γ A' u))
    rw [w410163, w012213] at this
    rw [this, re_ofReal_mul]
    exact mul_pos dA (w206271 G hP hD hL _ hu')
  · have : G.T g * G.N = G.N * G.T g := ((Commute.refl G.N).add_right ((c1.sub_right c2).smul_right I)).symm.eq
    exact ((hP _ n (G.T g)).1 _ _ this).2.symm

end w675311.w776185

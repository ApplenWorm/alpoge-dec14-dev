import P.M59725

namespace w439130.w902588.v581810

open scoped Classical NNReal

theorem w691729.v317341 (cl : w325526) (co : w186646) (la : w348560) (lo : w089938) {k F : Type} [Field k] [Field F]
    [Algebra k F] [w030724 k F] (X : Frame k F) (d : Derivation ℤ k k) {D : Finset (w877358 k F)} (hD : D.Nonempty)
    {z : w877358 k F → F} (hz : ∀ P ∈ D, P.v121985 (z P) = 1) (N₀ : ℕ) : ∃ a, ∃ N ≥ N₀, w076961 d a ∧ w071360 a D z N := by
  obtain ⟨a₀, ⟨ha₀, -⟩, -⟩ := (la k F X).1 d 0
  obtain ⟨D₁, N₁, hp⟩ := (lo k F X d a₀ ha₀).1
  obtain ⟨Q, hQ⟩ := hD
  obtain ⟨f, h1, h2⟩ := cl.w803016 k F ((D₁ ∪ X.K.support).erase Q) Q
    (fun P => -(a₀ P.v901826 / X.D P.v901826)) X.K (by simp)
  refine ⟨a₀ + v048733 X f, N₀ + 1 + ∑ x ∈ D, (x.v121985 ((a₀ + v048733 X f) (z x))).natAbs, by omega, w939697 ha₀ f,
    fun P hP => ⟨hz P hP, Or.inr ?_⟩, fun P hP => ?_⟩
  · have := Finset.single_le_sum (f := fun x : w877358 k F => (x.v121985 ((a₀ + v048733 X f) (z x))).natAbs)
      (fun _ _ => Nat.zero_le _) hP
    omega
  · have hp1 := P.w768506 cl.w477299
    have w713276 : P ≠ Q := fun h => hP (h ▸ hQ)
    by_cases hS : P ∈ (D₁ ∪ X.K.support).erase Q
    · have h0 := X.w489988 cl.w041664 cl.w348956 cl.w302471 P hp1
      convert (w337047 (X := X) co hp1 0 _).1 (by simpa using h1 P hS) using 1
      simp only [Derivation.add_apply, w810122]
      field_simp
      ring
    · have h3 : P ∉ D₁ ∧ X.K P = 0 := by simpa [w713276] using hS
      exact cl.w252861 k F P _ _ _ (hp.2 P h3.1) ((w337047 co hp1 0 f).1 (by simpa [h3.2] using h2 P hS w713276))

theorem w019753 : w828073 := by
  intro cl co la lo w072722 rc w785338 be fl L Ω F _ _ _ _ _ _ t ht hg X b S M hM d D hd hD
  obtain ⟨N₀, hN₀⟩ := fl L Ω F t ht hg X b S M hM D hD
  have hz : ∀ x ∈ D, x.v121985 (w481399 M x) = 1 := fun x hx => (rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)).1
  obtain ⟨i₁⟩ := S.pos
  obtain ⟨x₁, hx₁, -⟩ := hD.2.2 i₁
  obtain ⟨a₁, N, hN, ha₁, hp₁⟩ := w691729.v317341 cl co la lo X d ⟨x₁, hx₁⟩ hz N₀
  obtain ⟨w₀, hw₀, w814347⟩ := be L Ω F t ht hg X b S M hM (X.R (-1) (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)))
    (fun i => a₁ (M.z i)) (fun i => X.D (M.z i)) (cl.w581873 _ _ _)
  have hp : w071360 (a₁ + v048733 X (-w₀)) D (w481399 M) N := hp₁.add cl ((w021154 cl co hz _).2 (neg_mem hw₀))
  have ha := w939697 (X := X) ha₁ (-w₀)
  have ev : ∀ i, (a₁ + v048733 X (-w₀)) (M.z i) = a₁ (M.z i) - w₀ * X.D (M.z i) := fun i => by
    simp [sub_eq_add_neg]
  refine ⟨_, N, hd, ha, hD, hp, ?_⟩
  generalize a₁ + v048733 X (-w₀) = a at *
  simp only [← ev] at w814347
  by_contra! w619423
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₁, Finset.mem_univ _⟩ fun i => M.v i (a (M.z i))
  obtain ⟨c, hc⟩ := hM.group i₀ (a (M.z i₀))
  have le : ∀ i, M.v i (a (M.z i)) ≤ b.1 c := fun i => by
    rw [← hc, ← hi₀]
    exact Finset.le_sup (f := fun i => M.v i (a (M.z i))) (Finset.mem_univ i)
  have c1 : 1 < b.1 c := w619423.elim fun i hi => hi.trans_le (le i)
  have cp : 0 < b.1 c := zero_lt_one.trans c1
  have c0 : c ≠ 0 := by simpa using cp.ne'
  have w942729 : ∀ e, b.1 e ≤ 1 → b.1 (c⁻¹ * e) < 1 := fun e he => by
    rw [map_mul, map_inv₀, inv_mul_lt_iff₀ cp, mul_one]
    exact he.trans_lt c1
  have hI : Integral M b.1 (c⁻¹ • d) (algebraMap Ω F c⁻¹ • a) D N := by
    refine ⟨fun e => ?_, v229450 ha _, hD, hp.smul cl _, fun i => ?_⟩
    · rw [Derivation.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀ cp]
      exact (hd e).trans (le_mul_of_one_le_left' c1.le)
    · rw [Derivation.smul_apply, smul_eq_mul, map_mul, hM.ext, map_inv₀, inv_mul_le_iff₀ cp, mul_one]
      exact le i
  obtain ⟨hs, -, hn⟩ := w785338 L Ω F t ht hg X b S M hM _ _ D N hI fun l => w942729 _ ((hd _).trans (b.v179990 l))
  obtain ⟨w, hw, w573381, hr⟩ := hN₀ N hN _ hs fun β hβ => by
    obtain ⟨e, e0, -, he⟩ := (hM.par β).2.2 hβ
    refine (w072722 L Ω F t ht hg X b S M hM).2.1 _ _ _ (hn β hβ e he) ?_
    rw [w623087, map_zero, sub_zero, Derivation.smul_apply, smul_eq_mul, mul_div_assoc]
    refine w942729 _ ?_
    rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.2 (by simpa using e0))]
    exact hd e
  refine absurd (w814347 (w₀ + c • w) (add_mem hw₀ (Submodule.smul_mem _ _ ((w021154 cl co hz _).1 hw)))) ?_
  rw [not_le, hi₀, hc, Finset.sup_lt_iff cp]
  intro i _
  have h1 := (hM.tow398337.w511416 (hI.size i) (w573381 i)).1 (congrFun hr i).symm
  have h2 : a₁ (M.z i) - (w₀ + c • w) * X.D (M.z i) =
      c • ((algebraMap Ω F c⁻¹ • a) (M.z i) - v048733 X w (M.z i)) := by
    have : algebraMap Ω F c ≠ 0 := by simpa using c0
    simp only [Derivation.smul_apply, ev, w810122, Algebra.smul_def, map_inv₀, Algebra.algebraMap_self,
      RingHom.id_apply]
    field_simp
    ring
  rw [h2, hM.tow398337.w098248]
  exact mul_lt_of_lt_one_right cp h1

end w439130.w902588.v581810

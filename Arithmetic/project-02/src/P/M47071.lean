import P.M11120
import P.M32220

namespace w439130.w902588.w647378.w001147

open w439130.w902588

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem w455622 [w030724 k F] (hL : w325526) {P : w877358 k F} {E : v211053 k F}
    (hE : ∀ Q, Q ≠ P → E Q = 0) {h : F} (hh : h ∈ w169090 k E) {Q : w877358 k F} (hQ : Q ≠ P) :
    Q.v494659 0 h := by
  have := (hL.w335429 k F E h).mp hh Q
  rwa [hE Q hQ, neg_zero] at this

theorem v935271 [w030724 k F] (hL : w325526) (Q : w877358 k F) {h : F} (hh : Q.v494659 1 h) :
    Q.val h = 0 :=
  Q.v994837 hL.w633397 hL.w252861 hL.w041664 hL.w701526 (by simpa using hh)

theorem w439522 [w030724 k F] (hL : w325526) (Q : w877358 k F) {h : F} {c : k} {m : ℤ}
    (hm : 0 ≤ m) (hh : Q.v494659 m (h - algebraMap k F c)) : Q.v494659 0 h := by
  have e : h = (h - algebraMap k F c) + algebraMap k F c := by ring
  rw [e]
  exact hL.w252861 k F Q 0 _ _ (Q.w826404 hm hh) (Q.w133803 hL.w041664 c)

theorem w536317 [w030724 k F] (hL : w325526) (Q : w877358 k F) {z h : F} (hz : Q.v121985 z = 1) {m : ℤ}
    (hh : Q.v494659 (m + 1) h) : Q.v494659 m (h / z) := by
  have w333658 : z ≠ 0 := by
    rintro rfl
    rw [Q.v511322] at hz
    exact absurd hz (by norm_num)
  have hi : Q.v494659 (-1) z⁻¹ := Or.inr (by rw [Q.w926864 hL.w633397 w333658, hz])
  have := Q.w058150 hL.w633397 hh hi
  rw [div_eq_mul_inv]
  simpa using this

theorem w397396 [w030724 k F] (hL : w325526) (P : w877358 k F) (v : Fin 2 → F) (p : Fin 2 → k)
    (w752278 : (∃ Q : w877358 k F, ∀ i, Q.v494659 1 (v i - algebraMap k F (p i))) ∧
      ∀ Q : w877358 k F, (∀ i, Q.v494659 1 (v i - algebraMap k F (p i))) →
        (∀ Q' : w877358 k F, (∀ i, Q'.v494659 1 (v i - algebraMap k F (p i))) → Q' = Q) →
        ∀ i, Q.v494659 2 (v i - algebraMap k F (p i)))
    (hP : ∀ Q : w877358 k F, (∀ i, Q.v494659 1 (v i - algebraMap k F (p i))) → Q ≠ P) :
    ∃ (S : Finset (w877358 k F)) (τ : w877358 k F → F),
      (∀ Q ∈ S, ∀ i, Q.v494659 1 (v i - algebraMap k F (p i))) ∧ (∀ Q ∈ S, Q.v494659 0 (τ Q)) ∧
      ∀ E : v211053 k F, (∀ Q, Q ≠ P → E Q = 0) → ∃ lam : w169090 k E →ₗ[k] k,
        (∀ h : w169090 k E, (∃ g : MvPolynomial (Fin 2) k, (h : F) = MvPolynomial.aeval v g) →
          lam h = 0) ∧
        (∀ h : w169090 k E, (∀ Q ∈ S, Q.v494659 2 (h : F)) → lam h = 0) ∧
        (∀ h : w169090 k E, (∀ Q ∈ S, Q.v494659 2 ((h : F) - τ Q)) → lam h = 1) := by
  classical
  obtain ⟨⟨Q, hQ⟩, huniq⟩ := w752278
  have hM := hL.w633397
  have hA := hL.w252861
  have hC := hL.w041664
  have hV := hL.w701526
  have w724196 : ∀ R : w877358 k F, (∀ i, R.v494659 1 (v i - algebraMap k F (p i))) →
      ∀ g : MvPolynomial (Fin 2) k, R.val (MvPolynomial.aeval v g) = MvPolynomial.eval p g :=
    fun R hR g => R.v994837 hM hA hC hV
      (w932929 hL R v p (fun i => w439522 hL R zero_le_one (hR i)) hR g)
  by_cases h2 : ∃ Q' : w877358 k F, (∀ i, Q'.v494659 1 (v i - algebraMap k F (p i))) ∧ Q' ≠ Q
  · obtain ⟨Q', hQ', w713276⟩ := h2
    refine ⟨{Q, Q'}, fun R => if R = Q then 1 else 0, ?_, ?_, ?_⟩
    · intro R hR
      rcases Finset.mem_insert.mp hR with rfl | hR
      · exact hQ
      · rw [Finset.mem_singleton.mp hR]; exact hQ'
    · intro R _
      show R.v494659 0 (if R = Q then (1 : F) else 0)
      split_ifs
      · simpa using R.w133803 hC 1
      · exact Or.inl rfl
    intro E hE
    have hreg : ∀ R : w877358 k F, (∀ i, R.v494659 1 (v i - algebraMap k F (p i))) →
        ∀ h : w169090 k E, R.v494659 0 (h : F) := fun R hR h => w455622 hL hE h.2 (hP R hR)
    refine ⟨{ toFun := fun h => Q.val (h : F) - Q'.val (h : F), map_add' := ?_, map_smul' := ?_ },
      ?_, ?_, ?_⟩
    · intro h h'
      simp only [Submodule.coe_add]
      rw [Q.v854966 hM hA hC hV (hreg Q hQ h) (hreg Q hQ h'),
        Q'.v854966 hM hA hC hV (hreg Q' hQ' h) (hreg Q' hQ' h')]
      ring
    · intro c h
      simp only [Submodule.coe_smul, Algebra.smul_def, RingHom.id_apply]
      rw [Q.v939105 hM hA hC hV (Q.w133803 hC c) (hreg Q hQ h),
        Q'.v939105 hM hA hC hV (Q'.w133803 hC c) (hreg Q' hQ' h),
        Q.w154774 hM hA hC hV, Q'.w154774 hM hA hC hV]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      ring
    · rintro h ⟨g, hg⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hg, w724196 Q hQ g, w724196 Q' hQ' g, sub_self]
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [v935271 hL Q (Q.w826404 (by norm_num) (hh Q (by simp))),
        v935271 hL Q' (Q'.w826404 (by norm_num) (hh Q' (by simp))), sub_self]
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 := hh Q (by simp)
      have h0 := hh Q' (by simp)
      simp only [ite_true] at h1
      simp only [w713276, ite_false, sub_zero] at h0
      rw [Q.v994837 hM hA hC hV (c := 1) (by simpa using Q.w826404 (by norm_num) h1),
        v935271 hL Q' (Q'.w826404 (by norm_num) h0), sub_zero]
  · push Not at h2
    have w376242 := huniq Q hQ h2
    have hz := Q.w768506 hL.w477299
    have w333658 := Q.w211839 hL.w477299
    refine ⟨{Q}, fun _ => Q.v901826, ?_, ?_, ?_⟩
    · intro R hR
      rw [Finset.mem_singleton.mp hR]
      exact hQ
    · intro R hR
      rw [Finset.mem_singleton.mp hR]
      show Q.v494659 0 Q.v901826
      exact Or.inr (by rw [hz]; norm_num)
    intro E hE
    have hreg : ∀ h : w169090 k E, Q.v494659 0 (h : F) := fun h => w455622 hL hE h.2 (hP Q hQ)
    have hq : ∀ h : F, Q.v494659 0 h → Q.v494659 0 ((h - algebraMap k F (Q.val h)) / Q.v901826) :=
      fun h hh => w536317 hL Q hz (by simpa using Q.w086193 hV hh)
    let w162387 : F → k := fun h => Q.val ((h - algebraMap k F (Q.val h)) / Q.v901826)
    refine ⟨{ toFun := fun h => w162387 h, map_add' := ?_, map_smul' := ?_ }, ?_, ?_, ?_⟩
    · intro h h'
      simp only [Submodule.coe_add, w162387]
      have e : ((h : F) + h' - algebraMap k F (Q.val ((h : F) + h'))) / Q.v901826 =
          ((h : F) - algebraMap k F (Q.val h)) / Q.v901826 +
            ((h' : F) - algebraMap k F (Q.val h')) / Q.v901826 := by
        rw [Q.v854966 hM hA hC hV (hreg h) (hreg h'), map_add]
        ring
      rw [e, Q.v854966 hM hA hC hV (hq _ (hreg h)) (hq _ (hreg h'))]
    · intro c h
      simp only [Submodule.coe_smul, Algebra.smul_def, RingHom.id_apply, w162387]
      have e : (algebraMap k F c * h - algebraMap k F (Q.val (algebraMap k F c * h))) / Q.v901826 =
          algebraMap k F c * (((h : F) - algebraMap k F (Q.val h)) / Q.v901826) := by
        rw [Q.v939105 hM hA hC hV (Q.w133803 hC c) (hreg h), Q.w154774 hM hA hC hV, map_mul]
        ring
      rw [e, Q.v939105 hM hA hC hV (Q.w133803 hC c) (hq _ (hreg h)), Q.w154774 hM hA hC hV]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
    · rintro h ⟨g, hg⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk, w162387]
      rw [hg, w724196 Q hQ g]
      refine v935271 hL Q (w536317 hL Q hz ?_)
      simpa using w932929 hL Q v p (fun i => w439522 hL Q zero_le_one (hQ i)) w376242 g
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk, w162387]
      have h2' := hh Q (by simp)
      rw [v935271 hL Q (Q.w826404 (by norm_num) h2'), map_zero, sub_zero]
      exact v935271 hL Q (w536317 hL Q hz (by simpa using h2'))
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk, w162387]
      have h2' := hh Q (by simp)
      have w922698 : Q.v494659 1 Q.v901826 := Or.inr (by rw [hz])
      have h1 : Q.v494659 1 (h : F) := by
        have e : (h : F) = ((h : F) - Q.v901826) + Q.v901826 := by ring
        rw [e]
        exact hA k F Q 1 _ _ (Q.w826404 (by norm_num) h2') w922698
      rw [v935271 hL Q h1, map_zero, sub_zero]
      apply Q.v994837 hM hA hC hV
      have e : (h : F) / Q.v901826 - algebraMap k F 1 = ((h : F) - Q.v901826) / Q.v901826 := by
        rw [map_one, sub_div, div_self w333658]
      rw [e]
      exact w536317 hL Q hz (by simpa using h2')

end w439130.w902588.w647378.w001147

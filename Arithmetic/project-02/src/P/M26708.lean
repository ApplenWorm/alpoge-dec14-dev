import P.M35447
import P.M50120
import P.M32220

noncomputable section

namespace w439130.w902588.w647378.w816806

open w439130.w902588

section Regular

variable {K L : Type} [Field K] [Field L] [Algebra K L] [w030724 K L]

theorem w429411 (hL : w325526) (Y : Frame K L) (P : w877358 K L) (hx : P.v494659 0 Y.x) :
    0 ≤ Y.K P := by
  have hM := hL.w633397
  have hz := P.w768506 hL.w477299
  have w333658 := P.w211839 hL.w477299
  have w845572 := hL.w381394 K L Y P P.v901826 hz
  by_contra hneg
  replace hneg := not_le.mp hneg
  have hDz : P.v494659 0 (Y.D P.v901826) := Or.inr (by omega)
  have w028350 : ∀ f ∈ P.R, Y.D f ∈ P.R := by
    have h := (hL.w078483 K L P P.v901826 (Y.D.restrictScalars ℤ) 0 hz (fun c => by simp)).1
    exact fun f hf => h.mpr ((hL.w130204 K L P _).mpr hDz) f hf
  have w097748 : ∀ f, P.v494659 0 f → P.v494659 0 (Y.D f) := fun f hf =>
    (hL.w130204 K L P _).mp (w028350 f ((hL.w130204 K L P f).mpr hf))
  set t := Y.x - algebraMap K L (P.val Y.x) with ht
  have w038255 : P.v494659 1 t := P.w086193 hL.w701526 hx
  have w378312 : Y.D t = 1 := by rw [ht, map_sub, Y.hD, Y.D.map_algebraMap, sub_zero]
  have w846707 : t ≠ 0 := fun h => by rw [h, map_zero] at w378312; exact zero_ne_one w378312
  have w472461 : 1 ≤ P.v121985 t := w038255.resolve_left w846707
  rcases w472461.lt_or_eq with h2 | h1
  ·
    set w := t / P.v901826 with hw
    have hw0 : w ≠ 0 := div_ne_zero w846707 w333658
    have hw1 : P.v494659 1 w := Or.inr (by rw [hw, P.w620740 hM w846707 w333658, hz]; omega)
    have w895881 : t = P.v901826 * w := by rw [hw]; field_simp
    have hsum : P.v494659 1 (P.v901826 • Y.D w + w • Y.D P.v901826) := by
      refine hL.w252861 K L P 1 _ _ ?_ ?_
      · simpa using P.w058150 hM (Or.inr hz.ge : P.v494659 1 P.v901826) (w097748 w (P.w826404 (by norm_num) hw1))
      · simpa using P.w058150 hM hw1 hDz
    rw [← Derivation.leibniz, ← w895881, w378312] at hsum
    rcases hsum with h | h
    · exact one_ne_zero h
    · rw [P.v976526 hM] at h
      omega
  ·
    have h := hL.w381394 K L Y P t h1.symm
    rw [w378312, P.v976526 hM] at h
    omega

end Regular

section Ext

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] {i : k →+* k'} {j : F →+* F'}

theorem w365006 (hA : w707138) (hE : w856400 i j) (X : Frame k F) :
    ∃ D' : Derivation k' F' F', ∀ f, D' (j f) = j (X.D f) := by
  obtain ⟨-, -, -, -, -, -, -, w188932⟩ := hA k F k' F' i j hE
  obtain ⟨a, ha, hj⟩ := w188932 0 (X.D.restrictScalars ℤ) 0 (fun c => by simp) (fun c => by simp)
  have h0 : ∀ c, a (algebraMap k' F' c) = 0 := fun c => by rw [ha c]; simp
  refine ⟨{ toFun := a
            map_add' := map_add a
            map_smul' := fun c f => by
              simp only [RingHom.id_apply, Algebra.smul_def, Derivation.leibniz, h0,
                Algebra.algebraMap_self, mul_zero, add_zero]
            map_one_eq_zero' := a.map_one_eq_zero
            leibniz' := a.leibniz }, fun f => ?_⟩
  exact (hj f).trans (by simp)

omit [IsAlgClosed k'] in
theorem w041043 (hL : w325526) [w030724 k' F'] (X : Frame k F) (X' : Frame k' F')
    (hD : ∀ f, X'.D (j f) = j (X.D f)) (P : w877358 k F) (P' : w877358 k' F')
    (h : ∀ f, P'.v121985 (j f) = P.v121985 f) : X'.K P' = X.K P := by
  have hz := P.w768506 hL.w477299
  have hz' : P'.v121985 (j P.v901826) = 1 := by rw [h, hz]
  rw [hL.w381394 k' F' X' P' _ hz', hL.w381394 k F X P _ hz, hD, h]

theorem w509961 (hL : w325526) (hA : w707138) (hE : w856400 i j) (X : Frame k F)
    (X' : Frame k' F') (hx : X'.x = j X.x) (hD : ∀ f, X'.D (j f) = j (X.D f)) (P' : w877358 k' F')
    (h : ∀ f, P'.v494659 0 (j f)) : X'.K P' = 0 := by
  obtain ⟨hC', hg, -, -, hPl, w577635, -, -⟩ := hA k F k' F' i j hE
  have := hC'
  have hM := hL.w633397
  have w922905 : ∀ P : w877358 k F, ∃ Q : w877358 k' F', (∀ f, Q.v121985 (j f) = P.v121985 f) ∧
      ∀ Q' : w877358 k' F', (∀ f, Q'.v121985 (j f) = P.v121985 f) → Q' = Q := w577635
  choose φ hφ hu using w922905
  have hinj : Function.Injective φ := by
    intro P Q hPQ
    apply w877358.w906786
    ext f
    have hf : P.v121985 f = Q.v121985 f := by rw [← hφ P f, ← hφ Q f, hPQ]
    rw [hL.w130204 k F P f, hL.w130204 k F Q f]
    simp only [w877358.v494659, hf]
  have hnon : ∀ Q : w877358 k' F', Q ∉ Set.range φ → 0 ≤ X'.K Q := by
    intro Q hQ
    rcases hPl Q with ⟨P, hP⟩ | w894379
    · exact absurd ⟨P, (hu P Q hP).symm⟩ hQ
    · exact w429411 hL X' Q (by rw [hx]; exact w894379 X.x)
  have w257393 : ∀ P, X'.K (φ P) = X.K P := fun P => w041043 hL X X' hD P (φ P) (hφ P)
  set N : v211053 k' F' := X'.K - Finsupp.mapDomain φ X.K with hN
  have w595136 : ∀ Q, 0 ≤ N Q := by
    intro Q
    by_cases hQ : Q ∈ Set.range φ
    · obtain ⟨P, rfl⟩ := hQ
      simp [hN, Finsupp.mapDomain_apply_of_injective hinj, w257393]
    · simp [hN, Finsupp.mapDomain_of_notMem_range _ _ hQ, hnon Q hQ]
  have w795580 : N.v957260 = 0 := by
    rw [hN, v211053.w670036, hL.w350606 k' F' X', hg, ← hL.w350606 k F X]
    unfold v211053.v957260
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact sub_self _
  have hs : ∑ Q ∈ N.support, N Q = 0 := w795580
  have w990699 : ∀ Q, N Q = 0 := by
    intro Q
    by_contra hQ
    exact hQ ((Finset.sum_eq_zero_iff_of_nonneg fun Q _ => w595136 Q).mp hs Q
      (Finsupp.mem_support_iff.mpr hQ))
  have hP' : P' ∉ Set.range φ := by
    rintro ⟨P, rfl⟩
    have hp0 := P.w211839 hL.w477299
    rcases h P.v901826⁻¹ with h0 | h0
    · exact inv_ne_zero hp0 ((map_eq_zero j).mp h0)
    · rw [hφ, P.w926864 hM hp0, P.w768506 hL.w477299] at h0
      omega
  simpa [hN, Finsupp.mapDomain_of_notMem_range _ _ hP'] using w990699 P'

end Ext

end w439130.w902588.w647378.w816806

namespace w439130.w902588.w647378

open w439130.w902588 w816806

theorem w658357 : w647219 := by
  intro hL hA k F k' F' _ _ _ _ _ _ _ _ i j hE X
  obtain ⟨hC', -, -, -, -, -, w257914, -⟩ := hA k F k' F' i j hE
  have := hC'
  obtain ⟨D', hD'⟩ := w365006 hA hE X
  let X' : Frame k' F' := ⟨j X.x, D', by rw [hD', X.hD, map_one]⟩
  refine ⟨X', rfl, hD', fun n => ?_⟩
  refine w257914 (n • X.K + 0) (n • X'.K + 0) (fun P P' h => ?_) (fun P' h => ?_)
  · simp [w041043 hL X X' hD' P P' h]
  · simp [w509961 hL hA hE X X' rfl hD' P' h]

end w439130.w902588.w647378

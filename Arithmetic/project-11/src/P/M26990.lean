import P.M22050
import P.M61516

section

noncomputable section
namespace w403962.w820376.w057328
open w439130 w439130.V w357961 w357961.w560388.w846893 MvPolynomial w439130.V.w618655
  w820376.w057328.w670475
open w357961.w080701 (w702044)

section Main

private theorem w686104 {g g' : ℕ} (hg : g ≤ g') {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ}
    {𝓜 : w759676.w972680 γ s Φ Unit} {I : Ideal (MvPolynomial γ ℤ)} (h : v225906 g 𝓜 I) : v225906
        g' 𝓜 I := by
  unfold v225906 w003258.w069064 w596923 v992012 at *
  obtain ⟨h1, h2, hb1, hb2, ⟨w924906, w604278⟩, w957859, w535042⟩ := h
  have hp : 2 ^ g ≤ 2 ^ g' := Nat.pow_le_pow_right two_pos hg
  exact ⟨h1, h2, hb1.trans hg, ⟨hb2.1.trans hg, hb2.2.trans hp⟩,
    ⟨w924906.trans hg, fun k => ⟨(w604278 k).1.trans hg, (w604278 k).2.trans hp⟩⟩,
    fun f => ⟨(w957859 f).1.trans hg, fun k => ⟨((w957859 f).2 k).1.trans hg, ((w957859 f).2 k).2.trans hp⟩⟩,
    fun β => ⟨(w535042 β).1.trans hg, (w535042 β).2.trans hp⟩⟩

private theorem w735927 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (x : ℕ) :
    (x + 2) ^ 4 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  unfold w522146
  have h4 : 4 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ a + 10) 2)
  calc (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h4

private theorem w893407 {a : ℕ} {G G' : ℕ → ℕ} (w424931 : v155653 a G G') {g d E : ℕ}
    (w375690 : d ≤ g) (hE : E ≤ G (2 * g)) :
    d * G (2 * g) ≤ G' g ∧ E * g + d * G (2 * g) + d * (E * g + g) ≤ G' g := by
  have hG := w424931.1
  have w501123 : ∀ x, x ≤ (x + 2) ^ 4 := fun x =>
    le_trans (Nat.le_add_right x 2) (Nat.le_self_pow (by norm_num) _)
  have hle : ∀ x, x ≤ G x := fun x => (w501123 x).trans (w735927 hG x)
  have h2g : 2 * g ≤ G g := by
    refine le_trans ?_ (w735927 hG g)
    calc 2 * g ≤ (g + 2) * (g + 2) := by nlinarith
      _ = (g + 2) ^ 2 := by ring
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hby : G (2 * g) ≤ G (G g) := hG.1 h2g
  have hgy : g ≤ G (G g) := (hle g).trans (hle _)
  have hF : G (G (G g)) ≤ G' g := by
    have hmono : Monotone fun k => G^[k] g := monotone_nat_of_le_succ fun k => by
      simp only [Function.iterate_succ_apply']
      exact hle _
    have h3 : G^[3] g = G (G (G g)) := rfl
    rw [← h3]
    exact (hmono (by norm_num : 3 ≤ 9)).trans (w424931.2 g)
  generalize G (G g) = y at hby hgy hF
  generalize G (2 * g) = b at hby hE ⊢
  have w159705 : y * y + y * y + y * (y * y + y) ≤ (y + 2) ^ 4 := by
    have : (y + 2) ^ 4 = y * y * y * y + 8 * (y * y * y) + 24 * (y * y) + 32 * y + 16 := by ring
    rw [this]
    nlinarith [Nat.zero_le (y * y * y * y)]
  have w312585 := w735927 hG y
  have h1 : E * g ≤ y * y := Nat.mul_le_mul (hE.trans hby) hgy
  have h2 : d * b ≤ y * y := Nat.mul_le_mul (w375690.trans hgy) hby
  have h3 : d * (E * g + g) ≤ y * (y * y + y) :=
    Nat.mul_le_mul (w375690.trans hgy) (Nat.add_le_add h1 hgy)
  constructor <;> omega

theorem w701684 : w670475 := by
  intro a G G' w424931 hJC γ Φ _ _ s 𝓜 I n g hV hn hna p _ c hc P hP hgen
  classical
  have hV2 : v225906 (2 * g) 𝓜 I := w686104 (by omega) hV
  obtain ⟨hM, w428577, hB⟩ := hV
  unfold w003258.w069064 w596923 v992012 at hB
  obtain ⟨E, hE, w513829⟩ := hJC γ Φ s 𝓜 I n (2 * g) hV2 hn hna
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 0 < m + 1 := Nat.succ_pos m
  set d := 𝓜.W.natDegree with hd
  have w375690 : d ≤ g := hB.2.2.1.1
  have hdl : 𝓜.dl.totalDegree ≤ g := hB.2.1.1
  obtain ⟨w285842, hPb⟩ := w893407 w424931 w375690 hE
  set b := G (2 * g) with hb
  set w : ℝ := (p : ℝ) / (p : ℝ) ^ (m + 1) with hw
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := by
    rw [hw, div_le_one (by positivity)]
    calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ (m + 1) := pow_le_pow_right₀ hp1 (by omega)
  have hX : ∀ {ι : Type} (i : ι),
      (X (w670475.w614688 hm1 i) : v129527 (w702044 p) fun _ : ι => m + 1) ∈ w271546 p _ _ 1 w :=
    fun i => by
      rw [hw, ← w670475.w392598 (p := p) hm1 i]
      exact w670475.w825008 _
  obtain ⟨a₁, a₂, b₁, e₁, hK⟩ := w428577
  set w332740 : v129527 (w702044 p) (fun _ : Φ => m + 1) :=
    X (w670475.w614688 hm1 a₁) - X (w670475.w614688 hm1 a₂) with w051736
  have w794449 : w332740 ∈ w271546 p _ _ 1 w := Submodule.sub_mem _ (hX a₁) (hX a₂)
  have hQ : ∀ i : Fin d,
      P * w332740 ^ (i : ℕ) ∈ w271546 p (fun _ : Φ => m + 1) (w702044 p) 1 ((2 * g : ℕ) : ℝ) := fun i => by
    refine w670475.w076270 ?_ (w294710 hP (w539713 w794449 i))
    have hi : ((i : ℕ) : ℝ) ≤ g := by exact_mod_cast (i.2.le.trans w375690)
    have : ((i : ℕ) : ℝ) * w ≤ g := (mul_le_of_le_one_right (by positivity) hw1).trans hi
    push_cast
    linarith
  choose M w588167 w262441 using fun i : Fin d => w513829 p c hc (P * w332740 ^ (i : ℕ)) (hQ i)
  simp only [Nat.add_sub_cancel] at w262441
  obtain ⟨w902096, w432643⟩ : ∃ w902096 : Matrix (Fin d) (Fin d) (v129527 (w702044 p) fun _ : Fin s => m + 1),
      ∀ i j, M i j = w902096 i j :=
    ⟨Matrix.of M, fun _ _ => rfl⟩
  simp only [w432643] at w588167 w262441
  let pull : (v129527 (w702044 p) fun _ : Fin s => m + 1) →ₐ[w702044 p] v129527 (w702044 p) fun _ : Φ => m + 1 :=
    aeval fun u => X (w670475.w966563 (𝓜.fr 𝓜.root) u)
  have w290885 : ∀ (S : Type) [CommRing S] [Algebra (w702044 p) S] (T : w300491 p (Fin s) S)
      (Θ : WittVector p S) (v : w300491 p Φ S), w281707 𝓜 p c T Θ v →
      (∀ Q, ev (w702044 p) _ v (pull Q) = ev (w702044 p) _ T Q) ∧ ev (w702044 p) _ v w332740 = Θ.coeff 0 := by
    intro S _ _ T Θ v w167635
    have w577065 : w215010 I fun g => WittVector.map (algebraMap (w702044 p) S) (c g) :=
      w670475.w495945 (WittVector.map (algebraMap (w702044 p) S)) hc
    have hH := hM (WittVector p S) _ T Θ v w577065 w167635.1 w167635.2.1 w167635.2.2
    have hK' := hK (WittVector p S) _ T Θ v w577065 w167635.1 w167635.2.1 w167635.2.2
    refine ⟨fun Q => ?_, ?_⟩
    · have h : (ev (w702044 p) (fun _ : Φ => m + 1) v).comp pull = ev (w702044 p) _ T :=
        MvPolynomial.algHom_ext fun u => by
          simp only [AlgHom.comp_apply, pull, aeval_X]
          rw [w695311, w695311]
          exact congrArg (fun z => WittVector.coeff z u.1.2) (hH.2.2.1 u.1.1)
      exact DFunLike.congr_fun h Q
    · rw [w051736, map_sub, w695311, w695311, ← hK'.1, ← WittVector.constantCoeff_apply, map_sub]
      rfl
  set δ := w670475.v545052 p (m + 1) hm1 c 𝓜.dl with hδ
  have w098274 : ∀ (S : Type) [CommRing S] [Algebra (w702044 p) S] (T : w300491 p (Fin s) S) (Θ : WittVector p S)
      (v : w300491 p Φ S), w281707 𝓜 p c T Θ v → IsUnit (ev (w702044 p) _ T δ) := fun S _ _ T Θ v w167635 => by
    rw [hδ, w670475.w867422]
    exact w167635.1.map (WittVector.constantCoeff (p := p) (R := S))
  by_cases w522544 : δ = 0
  · refine ⟨1, w670475.w076270
      (by positivity) w670475.w860551, 0, Submodule.zero_mem _, one_ne_zero, ?_⟩
    intro S _ _ T Θ v w167635
    have hu := w098274 S T Θ v w167635
    rw [w522544, map_zero] at hu
    have : Subsingleton S := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 hu)
    exact Subsingleton.elim _ _
  set χ := w902096.charpoly with hχ
  have w376265 : ∀ k, χ.coeff k ∈ w271546 p _ _ 1 ((d : ℝ) * b) :=
    w670475.w767345 w902096 (Nat.cast_nonneg _) fun i j => w588167 i j
  have w285423 : δ ∈ w271546 p _ _ 1 ((g : ℝ) * w) := by
    have w849748 : δ = eval₂ (Int.castRingHom _)
        (Sum.elim
            (fun g => C ((c g).coeff 0)) fun i => X (w670475.w614688 hm1 i)) 𝓜.dl := rfl
    have h := w670475.w202275 (p := p) 𝓜.dl
      (Sum.elim
          (fun g => C ((c g).coeff 0)) fun i => X (w670475.w614688 hm1 i)) hw0 fun i => by
        cases i with
        | inl g => exact w670475.w076270 hw0 (w670475.w879107 _)
        | inr i => exact hX i
    rw [w849748]
    exact w670475.w076270 (mul_le_mul_of_nonneg_right (by exact_mod_cast hdl) hw0) h
  have hpd : ∀ {x : ℝ} {Q : v129527 (w702044 p) fun _ : Fin s => m + 1}, Q ∈ w271546 p _ _ 1 x →
      pull Q ∈ w271546 p (fun _ : Φ => m + 1) (w702044 p) 1 x := fun hQ =>
    w670475.w206469 _
        (fun u => by rw [← w670475.w855912 (𝓜.fr 𝓜.root) u]; exact w670475.w825008 _) hQ
  set w063846 := pull δ ^ (E * p ^ m) with w378312
  have w164553 : w063846 ∈ w271546 p _ _ 1 ((E : ℝ) * g) := by
    refine w670475.w076270 (le_of_eq ?_) (w539713 (hpd w285423) (E * p ^ m))
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    rw [hw]
    field_simp
    push_cast
    ring
  set P' := -(w063846 * ∑ k ∈ Finset.range d, pull (χ.coeff (k + 1)) * (w063846 * P) ^ k) with hP'
  have w949116 : P' ∈ w271546 p _ _ 1 ((E : ℝ) * g + ((d : ℝ) * b + d * (E * g + g))) := by
    refine Submodule.neg_mem _ (w294710 w164553 (Submodule.sum_mem _ fun k hk => ?_))
    have hk : (k : ℝ) ≤ d := by exact_mod_cast (Finset.mem_range.1 hk).le
    refine w670475.w076270 ?_ (w294710 (hpd (w376265 (k + 1))) (w539713 (w294710 w164553 hP) k))
    have : (0 : ℝ) ≤ E * g + g := by positivity
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hk this)
  refine ⟨χ.coeff 0, w670475.w076270 (by exact_mod_cast w285842) (w376265 0), P',
    w670475.w076270 (by exact_mod_cast (le_of_eq_of_le (by ring) hPb)) w949116, ?_, ?_⟩
  · have w557112 : w902096.det ≠ 0 := by
      obtain ⟨w514675, w772609, w654060, w141885, w000959, w573712⟩ := w670475.w725995 𝓜 hm1 c hM hc
      have : IsDomain (Localization.Away δ) :=
        IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors w522544)
      have hpu := w290885 _ w514675 w772609 w654060 w141885
      have w908846 : ∀ i : Fin d, ((w002467 (fun g => WittVector.map
          (algebraMap (w702044 p) (AdjoinRoot (w670475.w641308 𝓜 hm1 c))) (c g)) w514675 𝓜.dl).coeff 0
              ^
            (E * p ^ m) *
            ev (w702044 p) _ w654060 P) * AdjoinRoot.root _ ^ (i : ℕ) =
          ∑ j : Fin d, algebraMap (Localization.Away δ) _ (algebraMap _ _ (w902096 i j)) *
            AdjoinRoot.root _ ^ (j : ℕ) := fun i => by
        have h := w262441 i _ w514675 w772609 w654060 w141885
        rw [map_mul, map_pow, hpu.2, w573712] at h
        simp only [w000959] at h
        rw [mul_assoc]
        exact h
      generalize w003997 : ((w002467 (fun g => WittVector.map
          (algebraMap (w702044 p) (AdjoinRoot (w670475.w641308 𝓜 hm1 c))) (c g)) w514675 𝓜.dl).coeff 0
              ^
            (E * p ^ m) *
            ev (w702044 p) _ w654060 P) = w619415 at w908846
      have w295639 := w670475.w567816 𝓜 hm1 c
      have hdim : (AdjoinRoot.powerBasis' w295639).dim = d := by
        rw [AdjoinRoot.powerBasis'_dim, w670475.w641308, (𝓜.monic.1.map _).natDegree_map,
          𝓜.monic.1.natDegree_map]
      let bs := (AdjoinRoot.powerBasis' w295639).basis.reindex (finCongr hdim)
      have hbs : ∀ k : Fin d, bs k = AdjoinRoot.root _ ^ (k : ℕ) := fun k => by
        simp [bs, Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
      have w841431 : Algebra.leftMulMatrix bs w619415 =
          (w902096.map (algebraMap _ (Localization.Away δ))).transpose := by
        ext k j
        rw [Algebra.leftMulMatrix_eq_repr_mul, hbs j, w908846 j]
        have : ∑ l : Fin d, algebraMap (Localization.Away δ) (AdjoinRoot (w670475.w641308 𝓜
            hm1 c))
              (algebraMap _ _ (w902096 j l)) * AdjoinRoot.root _ ^ (l : ℕ) =
            ∑ l, (algebraMap _ (Localization.Away δ) (w902096 j l)) • bs l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hbs l, Algebra.smul_def]
        rw [this, Module.Basis.repr_sum_self]
        rfl
      have hnorm :
          Algebra.norm (Localization.Away δ) w619415 = algebraMap _ (Localization.Away δ) w902096.det := by
        rw [Algebra.norm_eq_matrix_det bs, w841431, Matrix.det_transpose, RingHom.map_det]
        rfl
      have w713276 := w670475.w228557 𝓜 hm1 c w522544 w514675 w000959 w619415 fun Ω _ _ ψ hinj => by
        have w428092 := w670475.w708860 𝓜 (WittVector.map (ψ : _ →+* Ω)) w141885
        have hc' : (fun g => WittVector.map (ψ : _ →+* Ω)
            (WittVector.map (algebraMap (w702044 p) (AdjoinRoot (w670475.w641308 𝓜 hm1 c))) (c
                g))) =
            fun g => WittVector.map (algebraMap (w702044 p) Ω) (c g) := by
          funext g
          ext j
          simp only [WittVector.map_coeff, RingHom.coe_coe, AlgHom.commutes]
        rw [hc'] at w428092
        have hP0 := hgen Ω _ _ _ w428092 hinj
        have h1 : ψ (ev (w702044 p) _ w514675 δ) =
            ev (w702044 p) _ (fun i => WittVector.map (ψ : _ →+* Ω) (w514675 i)) δ :=
          w968919 ψ w514675 δ
        rw [hδ, w670475.w867422, w670475.w867422] at h1
        rw [← w003997, map_mul, map_pow, h1, w968919]
        have hu := w428092.1.map (WittVector.constantCoeff (p := p) (R := Ω))
        exact mul_ne_zero (pow_ne_zero _ hu.ne_zero) hP0
      intro h0
      apply w713276
      rw [hnorm, h0, map_zero]
    intro h0
    apply w557112
    rw [Matrix.det_eq_sign_charpoly_coeff, ← hχ, h0, mul_zero]
  · intro S _ _ T Θ v w167635
    obtain ⟨w275348, w212091⟩ := w290885 S T Θ v w167635
    have w850485 : ev (w702044 p) _ v w063846 =
        (w002467 (fun g => WittVector.map (algebraMap (w702044 p) S) (c g)) T 𝓜.dl).coeff 0 ^
          (E * p ^ m) := by
      rw [w378312, map_pow, w275348, hδ, w670475.w867422]
    have w908846 : ∀ i : Fin d, ∑ j, ev (w702044 p) _ T (w902096 i j) * Θ.coeff 0 ^ (j : ℕ) =
        ((w002467 (fun g => WittVector.map (algebraMap (w702044 p) S) (c g)) T 𝓜.dl).coeff 0 ^
          (E * p ^ m) *
          ev (w702044 p) _ v P) * Θ.coeff 0 ^ (i : ℕ) := fun i => by
      rw [← w262441 i S T Θ v w167635, map_mul, map_pow, w212091]
      ring
    generalize (w002467
        (fun g => WittVector.map (algebraMap (w702044 p) S) (c g)) T 𝓜.dl).coeff 0 ^
        (E * p ^ m) = D
      at w908846 w850485
    rcases Nat.eq_zero_or_pos d with w579870 | w372449
    · have w537358 : 𝓜.W = 1 := (Polynomial.Monic.natDegree_eq_zero 𝓜.monic.1).1 w579870
      have h1 := congrArg (fun z : WittVector p S => z.coeff 0) w167635.2.1
      simp only [w537358, w678977, Polynomial.eval₂_one, WittVector.one_coeff_zero,
        WittVector.zero_coeff] at h1
      have : Subsingleton S := subsingleton_of_zero_eq_one h1.symm
      exact Subsingleton.elim _ _
    set w' : Fin d → S := fun j => Θ.coeff 0 ^ (j : ℕ) with hw'
    have w619250 : (w902096.map (ev (w702044 p) (fun _ : Fin s => m + 1) T).toRingHom).mulVec w' =
        (D * ev (w702044 p) _ v P) • w' := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hw']
      exact w908846 i
    have w618489 := w670475.w070860 _ w' _ w619250
      (w902096.map (ev (w702044 p) (fun _ : Fin s => m + 1) T).toRingHom).charpoly
    rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec, Matrix.charpoly_map] at w618489
    have h0 := congrFun w618489 ⟨0, w372449⟩
    have hlt : (χ.map (ev (w702044 p) (fun _ : Fin s => m + 1) T).toRingHom).natDegree < d + 1 :=
      lt_of_le_of_lt Polynomial.natDegree_map_le
        (by rw [hχ, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega)
    rw [← hχ] at h0
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, hw', pow_zero, mul_one] at h0
    rw [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ'] at h0
    simp only [Polynomial.coeff_map, pow_zero, mul_one, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at h0
    have hs : ∑ k ∈ Finset.range d,
        ev (w702044 p) _ T (χ.coeff (k + 1)) * (D * ev (w702044 p) _ v P) ^ (k + 1) =
        (D * ev (w702044 p) _ v P) *
          ∑ k ∈ Finset.range d, ev (w702044 p) _ T (χ.coeff (k + 1)) * (D * ev (w702044 p) _ v P) ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hP']
    simp only [map_neg, map_mul, map_sum, map_pow, w275348, w850485]
    linear_combination (-1 : S) * h0 - hs

end Main

end w403962.w820376.w057328

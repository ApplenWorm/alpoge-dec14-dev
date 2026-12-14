import P.M68921
import P.M66836

section

noncomputable section
namespace w403962.w820376.w233111.v717933
open w439130 w820376.w057328

theorem w552000 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ w351061.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem w389360 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : (b + 2) ^ (2 * a + 4) ≤
    G b := by
  refine le_trans ?_ (hG.2 b)
  unfold w522146
  calc (b + 2) ^ (2 * a + 4) ≤ (a + b + 2) ^ (2 * a + 4) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem v190449 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) _) (w389360 hG b)

theorem w609506 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) {x y u : ℕ} (hx : x ≤ u) (hy : y ≤ u) :
    x * y + x + y + 1 ≤ G u := by
  refine le_trans ?_ (w389360 hG u)
  calc x * y + x + y + 1 = (x + 1) * (y + 1) := by ring
    _ ≤ (u + 2) * (u + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (u + 2) ^ 2 := by ring
    _ ≤ (u + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)

theorem v312080 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans
                   ((Nat.le_add_right _ 2).trans (v190449 hG _))

theorem w010388 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : a ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold w522146
  exact le_trans (by omega) (Nat.le_self_pow (by positivity) _)

theorem w035026 {u v : ℕ} {A X : ℝ} (hX : 1 ≤ X) (hA : A ≤ v * X) :
    (u : ℝ) * (1 + A) ≤ ((u * v + u + v + 1 : ℕ) : ℝ) * X := by
  push_cast
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have w573381 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  nlinarith [mul_le_mul_of_nonneg_left hA hu]

end w403962.w820376.w233111.v717933

namespace w403962.w820376.w057328
open w439130 w439130.V MvPolynomial w439130.V.w618655 w820376.w233111 w820376.w233111.v717933
  w820376.w233111.w135970 _root_.w351061
open Fintype (card)

theorem w409981 (relation : w233111.w552629) (derivative : w233111.w080192)
    (factor : w233111.w681319) :
    w221525 := by
  intro a G G' w424931 hquot w468319 w313138 g s F K γ ι _ _ _ _ _ _ c e ρ x hι hγ hρ hx hind
  classical
  have hG := w424931.1
  have hB : ∀ i, G^[i + 1] g = G (G^[i] g) := fun i => Function.iterate_succ_apply' G i g
  have w846333 : ∀ i {u v : ℕ}, u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[i + 1] g :=
    fun i _ _ hu w573381 => (hB i).symm ▸ w233111.v717933.w609506 hG hu w573381
  have hmono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g :=
      fun h => w233111.v717933.v312080 hG g h
  set S := ∑ k, ht (c k) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => w233111.v717933.w552000 (c k)
  obtain ⟨P, hPb, hP0, hPx⟩ := relation a G hG w468319 g s F K γ ι c e ρ x hι hρ hx
  obtain ⟨V, μ, hVW, hV1, hμ, hVx, w553822, hxl⟩ :=
      derivative s F K ι (w408800.v126221.subst c P) x (x ∘ e) hP0 hind hPx
  have w000035 : (w408800.v126221.subst c P).totalDegree ≤ G^[2] g := by
    refine le_trans ?_ hPb.1
    exact w233111.w135970.w302445 _ (fun j => by
      rcases j with k | j
      · exact (totalDegree_C _).le.trans zero_le_one
      · exact (totalDegree_X j).le) P
  have w767568 : V.totalDegree ≤ G^[2] g := (w233111.w135970.w230874 hP0
      hVW).trans w000035
  have hs : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  have hcard : card (ι ⊕ Option (Fin s)) ≤ 2 * a + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega
  have w369059 : ∀ α, ht ((w408800.v126221.subst c P).coeff α) ≤ G (G^[2] g) * (1 + S) := by
    intro α
    rw [w233111.w135970.w818394,
        w233111.w135970.w110753]
    exact hquot _ F γ c _ ⟨_, 1, w408800.v483322.w450958.w887712
        (w408800.v483322.w450958.w903527 hPb Sum.swap) α,
        w233111.w135970.w002415 _, by simp,
      by simp⟩
  have w266820 := w313138 (G^[2] g) F (ι ⊕ Option (Fin s)) (w408800.v126221.subst c P) V _ hcard
      hP0 w000035 w369059 hVW hV1
  set w741417 : K := ∑ l, (μ l : K) * x l with w823514
  have w305682 : ∀ R : MvPolynomial (ι ⊕ Option (Fin s)) F,
      aeval (fun o : Option (Fin s) => o.elim w741417 (x ∘ e)) (w233111.w135970.w768094 μ R) =
          aeval (w233111.w652857 μ x (x ∘ e)) R := by
    intro R
    rw [w233111.w135970.w768094, ← AlgHom.comp_apply, comp_aeval]
    refine congrArg (fun f => aeval f R) (funext fun i => ?_)
    rcases i with l | (_ | i) <;> simp [w233111.w652857, w823514]
  set V₁ := w233111.w135970.w768094 μ V with hV₁
  have w074993 : aeval (fun o : Option (Fin s) => o.elim w741417 (x ∘ e)) V₁ = 0 := by
    rw [hV₁, w305682]; exact hVx
  have w736684 : V₁ ≠ 0 := by
    intro h0
    apply w553822
    rw [← w305682, ← w233111.w135970.w367162, ← hV₁, h0, map_zero, map_zero]
  obtain ⟨V₂, w533576, w333850, w944993, w579870, w159613⟩ := factor s F K V₁ w741417 (x ∘ e) w736684 hind w074993
  have w708843 : V₁.totalDegree ≤ G^[2] g := (w233111.w135970.w858936 μ
      V).trans w767568
  have w122230 : V₂.totalDegree ≤ G^[2] g := (w233111.w135970.w230874 w736684
      w533576).trans w708843
  have h2 : 2 ≤ G^[2] g :=
      by rw [hB 1]; exact (Nat.le_add_left 2 _).trans (w233111.v717933.v190449 hG _)
  have w755456 : ∀ {τ : Type} (i : τ ⊕ (ι ⊕ Option (Fin s))), v992012 (G^[2] g)
      ((Sum.elim (fun k => X (Sum.inl k))
        (Sum.elim (fun l => C (μ l : ℤ)) (fun o => X (Sum.inr o)))) i :
            MvPolynomial (τ ⊕ Option (Fin s)) ℤ) := by
    intro τ i
    rcases i with k | l | o
    · exact w408800.v483322.w450958.w586498
        (by omega) (w408800.v483322.w450958.w721313 _)
    · refine w408800.v483322.w450958.w191211 ?_
      simpa using (hμ l).trans (w000035.trans Nat.lt_two_pow_self.le)
    · exact w408800.v483322.w450958.w586498
        (by omega) (w408800.v483322.w450958.w721313 _)
  have w444152 : ∀ {τ : Type} {m : ℕ} {R : MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ}, v992012 m R →
      v992012 (m + m * G^[2] g) (w233111.w135970.w155934 μ R) :=
          fun hR => w408800.v483322.w450958.w459499 hR _ w755456
  have w788384 : ∀ β, ht (V₁.coeff β) ≤ G ((V.totalDegree + 1 + V.support.card) +
      (V.totalDegree + 1 + V.support.card) * G^[2] g) * (1 + ∑ α : V.support, ht (V.coeff α)) := by
    intro β
    have w814471 : V₁ = w233111.w135970.w301538
        (fun α : V.support => V.coeff α)
            (w233111.w135970.w155934 μ (w233111.w135970.w630204 V id)) := by
      rw [w233111.w135970.w579865,
          w233111.w135970.w044796 V id _ (fun _ => rfl)]
    rw [w814471, w233111.w135970.w110753]
    exact hquot _ F V.support _ _ ⟨_, 1, w408800.v483322.w450958.w887712
      (w408800.v483322.w450958.w903527 (w444152
          (w233111.w135970.w341570 V id)) Sum.swap) β,
              w233111.w135970.w002415 _, by simp, by simp⟩
  have w439582 : card (Option (Fin s)) ≤ 2 * a + 1 := by simp; omega
  obtain ⟨d, hd⟩ : ∃ d, V₂.degreeOf none = d := ⟨_, rfl⟩
  rw [hd] at w579870 w159613
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero w579870.ne'
  have hQ₂ : (optionEquivLeft F (Fin s) V₂).natDegree = d + 1 :=
      (natDegree_optionEquivLeft F V₂).trans hd
  set c' : γ ⊕ (V.support ⊕ V₂.support) → F :=
      Sum.elim c (Sum.elim (fun α => V.coeff α) (fun β => V₂.coeff β))
    with hc'
  obtain ⟨w550882, w412011, w261830⟩ : ∃ w550882 : MvPolynomial
      ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ (ι ⊕ Option (Fin s))) ℤ,
          w233111.w135970.w301538 c' w550882 = V ∧
          v992012 (V.totalDegree + 1 + V.support.card) w550882 :=
    ⟨w233111.w135970.w630204 V
        fun α => Sum.inr (Sum.inl α), w233111.w135970.w044796 _ _ _
            fun _ => rfl,
        w233111.w135970.w341570 _ _⟩
  obtain ⟨W₂, w082805, w602254⟩ : ∃ W₂ : Polynomial
      (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ), W₂.map
          (w233111.w135970.w301538 c').toRingHom =
        optionEquivLeft F (Fin s) V₂ ∧ w596923 (V₂.totalDegree + 1 + V₂.support.card) W₂ :=
    ⟨w233111.w135970.v324270 (w233111.w135970.w630204 V₂
        fun β => Sum.inr (Sum.inr β)), by
        rw [w233111.w135970.w465304, w233111.w135970.w044796
            V₂ (fun β => Sum.inr (Sum.inr β)) c' fun _ => rfl],
      w233111.w135970.w776422 (w233111.w135970.w341570 _
          _)⟩
  have hℓ : w233111.w135970.w301538 c' (W₂.coeff (d + 1)) = (optionEquivLeft F (Fin
      s) V₂).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hQ₂, ← w082805, Polynomial.coeff_map]; rfl
  have w122429 : w233111.w135970.w301538 c' (W₂.coeff (d + 1)) ≠ 0 := by
    rw [hℓ, Ne, Polynomial.leadingCoeff_eq_zero, EmbeddingLike.map_eq_zero_iff]
    rintro rfl
    simp at hd
  obtain ⟨w260298, w751011, w287275⟩ : ∃ w260298 : Polynomial
      (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ), w260298.map
          (w233111.w135970.w301538 c').toRingHom =
        optionEquivLeft F (Fin s) (w233111.w135970.w768094 μ (pderiv (Sum.inr none) V)) ∧
          w596923 (2 * (V.totalDegree + 1 + V.support.card) + 2 *
              (V.totalDegree + 1 + V.support.card) * G^[2] g) w260298 :=
    ⟨w233111.w135970.v324270 (w233111.w135970.w155934 μ (pderiv (Sum.inr
        (Sum.inr none)) w550882)),
      by rw [w233111.w135970.w465304, w233111.w135970.w579865,
           ← w233111.w135970.w172513, w412011],
      w233111.w135970.w776422 (w444152
          (w408800.v483322.w450958.w954167 w261830 _))⟩
  have hA : ∀ l, ∃ w921982 : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      w921982.map (w233111.w135970.w301538 c').toRingHom =
        optionEquivLeft F (Fin s) (w233111.w135970.w768094 μ (-pderiv (Sum.inl l) V)) ∧
          w596923 (2 * (V.totalDegree + 1 + V.support.card) + 2 *
              (V.totalDegree + 1 + V.support.card) * G^[2] g) w921982 := fun l =>
    ⟨w233111.w135970.v324270 (w233111.w135970.w155934 μ (-pderiv (Sum.inr
        (Sum.inl l)) w550882)),
      by rw [w233111.w135970.w465304, w233111.w135970.w579865,
           map_neg, ← w233111.w135970.w172513, w412011],
      w233111.w135970.w776422 (w444152
          (w408800.v483322.w450958.w480969
              (w408800.v483322.w450958.w954167 w261830 _)))⟩
  choose w921982 w783834 w914168 using hA
  have he := w233111.w135970.w993745 c' (x ∘ e)
  have w432456 : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K),
      w678977 (algebraMap F K ∘ c') (x ∘ e) y q =
        (q.map (w233111.w135970.w301538 c').toRingHom).eval₂ (aeval (x ∘
            e)).toRingHom y := by
    intro q y
    rw [w678977, Polynomial.eval₂_map, ← he]
  have hsum : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K)
      (D : ℕ), (q.map (w233111.w135970.w301538 c').toRingHom).natDegree ≤ D →
        ∑ k ∈ Finset.range (D + 1), w002467 (algebraMap F K ∘ c') (x ∘ e) (q.coeff k) * y ^ k
            =
          w678977 (algebraMap F K ∘ c') (x ∘ e) y q := by
    intro q y D hD
    rw [w432456, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hD)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he, Polynomial.coeff_map]
    rfl
  have w127989 : w002467 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ≠ 0 := by
    rw [he]
    exact fun h => w122429 (hind (h.trans (map_zero _).symm))
  have w269974 : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ))
      (D : ℕ), (q.map (w233111.w135970.w301538 c').toRingHom).natDegree ≤ D →
        w678977 (algebraMap F K ∘ c') (x ∘ e)
            (w002467 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * w741417)
          (w233111.w135970.v563462 (W₂.coeff (d + 1)) D q) =
        w002467 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ^ D * w678977
            (algebraMap F K ∘ c')
            (x ∘ e) w741417 q := by
    intro q D hD
    rw [w678977, w233111.w135970.w517152, hsum q w741417 D hD]
  have w500740 : w678977 (algebraMap F K ∘ c') (x ∘ e) w741417 w260298 =
      aeval (w233111.w652857 μ x (x ∘ e)) (pderiv (Sum.inr none) V) := by
    rw [w432456, w751011, w233111.w135970.w468602, w305682]
  have hAv : ∀ l, w678977 (algebraMap F K ∘ c') (x ∘ e) w741417 (w921982 l) =
      -aeval (w233111.w652857 μ x (x ∘ e)) (pderiv (Sum.inl l) V) := by
    intro l
    rw [w432456, w783834, w233111.w135970.w468602, w305682, map_neg]
  have w730395 : w678977 (algebraMap F K ∘ c') (x ∘ e) w741417 W₂ = 0 := by
    rw [w432456, w082805, w233111.w135970.w468602]
    exact w944993
  have w945242 : (w233111.w135970.v563462 (W₂.coeff (d + 1)) d W₂).degree < ↑(d + 1) :=
    Polynomial.degree_le_natDegree.trans_lt
        (by exact_mod_cast Nat.lt_succ_of_le
              (w233111.w135970.w956227 _ d W₂))
  have w552961 : (Polynomial.X ^ (d + 1) + w233111.w135970.v563462 (W₂.coeff (d + 1)) d
      W₂).degree = ↑(d + 1) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
        Polynomial.degree_X_pow]
  have w133151 : w678977 (algebraMap F K ∘ c') (x ∘ e)
      (w002467 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * w741417)
      (Polynomial.X ^ (d + 1) + w233111.w135970.v563462 (W₂.coeff (d + 1)) d W₂) = 0 := by
    have h1 := hsum W₂ w741417 (d + 1) (by rw [w082805, hQ₂])
    rw [w730395, Finset.sum_range_succ] at h1
    rw [w678977, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
        w233111.w135970.w517152]
    linear_combination (w002467 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1))) ^ d * h1
  have hθ : w002467 (algebraMap F K ∘ c') x (rename (Sum.map id e) (W₂.coeff (d + 1)) *
      ∑ l, C (μ l : ℤ) * X (Sum.inr l)) =
          w002467 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * w741417 := by
    rw [map_mul, map_sum, w823514]
    congr 1
    · simp [w002467, eval₂_rename, Sum.elim_comp_map]
    · simp [w002467]
  have hBD : (w260298.map (w233111.w135970.w301538 c').toRingHom).natDegree ≤
      2 * (V.totalDegree + 1 + V.support.card) + 2 *
          (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    Polynomial.natDegree_map_le.trans (w287275.1.trans (Nat.le_add_right _ _))
  have hAD : ∀ l, ((w921982 l).map (w233111.w135970.w301538 c').toRingHom).natDegree ≤
      2 * (V.totalDegree + 1 + V.support.card) + 2 *
          (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    fun l => Polynomial.natDegree_map_le.trans ((w914168 l).1.trans (Nat.le_add_right _ _))
  have hg : ∀ {i j u v : ℕ}, i + 1 = j → u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[j] g :=
    fun hij hu w573381 => hij ▸ (hB _).symm ▸ w233111.v717933.w609506 hG hu w573381
  have hfin : ∀ {i u : ℕ}, u ≤ G^[i] g → i ≤ 9 → u ≤ G' g :=
      fun hu hi => (hu.trans (hmono hi)).trans (w424931.2 g)
  have w127074 : V.support.card ≤ G^[3] g := by
    refine (w233111.w135970.w828408 V).trans ?_
    rw [hB 2]
    refine le_trans ?_ (w233111.v717933.w389360 hG _)
    calc (V.totalDegree + 1) ^ card (ι ⊕ Option (Fin s)) ≤
          (G^[2] g + 2) ^ card (ι ⊕ Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have w533882 : V₂.support.card ≤ G^[3] g := by
    refine (w233111.w135970.w828408 V₂).trans ?_
    rw [hB 2]
    refine le_trans ?_ (w233111.v717933.w389360 hG _)
    calc (V₂.totalDegree + 1) ^ card (Option (Fin s)) ≤ (G^[2] g + 2) ^ card (Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have h23 : G^[2] g ≤ G^[3] g := hmono (by norm_num)
  have w777271 : G^[2] g ≤ G^[4] g := hmono (by norm_num)
  have hn₁ : V.totalDegree + 1 + V.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (w767568.trans h23) w127074
    omega
  have hn₂ : V₂.totalDegree + 1 + V₂.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (w122230.trans h23) w533882
    omega
  set n₁ := V.totalDegree + 1 + V.support.card with w235807
  set n₂ := V₂.totalDegree + 1 + V₂.support.card with w646580
  have hm₁ : 2 * n₁ + 2 * n₁ * G^[2] g ≤ G^[6] g := by
    have h5 := hg (by norm_num : 4 + 1 = 5) hn₁ hn₁
    have w911673 := hg (by norm_num : 5 + 1 = 6) (u := 2 * n₁) (v := G^[2] g) (by omega)
        (hmono (by norm_num))
    omega
  have hD : 2 * n₁ + 2 * n₁ * G^[2] g + n₂ ≤ G^[7] g := by
    have := hg (by norm_num : 6 + 1 = 7) hm₁ (hn₂.trans (hmono (by norm_num)))
    omega
  set D := 2 * n₁ + 2 * n₁ * G^[2] g + n₂ with w134855
  have w879432 : D + D + D * D ≤ G' g := hfin (i := 8)
      (by have := hg (by norm_num : 7 + 1 = 8) hD hD; omega)
    (by norm_num)
  have w670494 : v992012 D (W₂.coeff (d + 1)) := w408800.v483322.w450958.w586498
      (by omega) (w602254.2 (d + 1))
  refine ⟨γ ⊕ (V.support ⊕ V₂.support), inferInstance, c', Sum.inl,
    rename (Sum.map id e) (W₂.coeff (d + 1)) * ∑ l, C (μ l : ℤ) * X (Sum.inr l),
    Polynomial.X ^ (d + 1) + w233111.w135970.v563462 (W₂.coeff (d + 1)) d W₂,
    w233111.w135970.v563462 (W₂.coeff (d + 1)) (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g +
      (V₂.totalDegree + 1 + V₂.support.card)) w260298,
    fun l => w233111.w135970.v563462 (W₂.coeff (d + 1))
        (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g +
      (V₂.totalDegree + 1 + V₂.support.card)) (w921982 l),
    ⟨rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_, Polynomial.monic_X_pow_add w945242, ?_⟩
  rotate_left 6
  · dsimp only
    rw [hθ]
    refine ⟨w133151, w233111.w135970.w615459 c' (x ∘ e) w741417 _ (d + 1) _ w552961 w122429 w159613,
        ?_, fun l => ?_⟩
    · rw [w269974 w260298 _ hBD, w500740]
      exact mul_ne_zero (pow_ne_zero _ w127989) w553822
    · rw [w269974 w260298 _ hBD, w269974 (w921982 l) _ (hAD l), w500740, hAv l, ← hxl l]
      ring
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h4 := hg (by norm_num : 3 + 1 = 4) w127074 w533882
    have w504046 : g ≤ G^[4] g := hmono (i := 0) (by norm_num)
    have h5 := hg (by norm_num : 4 + 1 = 5) (hγ.trans w504046) (v := V.support.card + V₂.support.card)
        (le_trans (by omega) h4)
    exact hfin (i := 5) (le_trans (by omega) h5) (by norm_num)
  · have hX : (1 : ℝ) ≤ 1 + S := by linarith
    have hcast : ∀ {i j : ℕ}, i ≤ j → ((G^[i] g : ℕ) : ℝ) * (1 + S) ≤
        ((G^[j] g : ℕ) : ℝ) * (1 + S) :=
      fun h => mul_le_mul_of_nonneg_right (by exact_mod_cast hmono h) (by linarith)
    have hV4 : ∀ α, ht (V.coeff α) ≤ (G^[4] g : ℝ) * (1 + S) := fun α =>
      (w266820 α).trans ((w233111.v717933.w035026 (u := G (G^[2] g)) (v := G (G^[2] g)) hX
          le_rfl).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hg (by norm_num : 3 + 1 = 4) (hB 2).ge
                                          (hB 2).ge)
          (by linarith)))
    have w149482 : ∑ α : V.support, ht (V.coeff α) ≤
        ((V.support.card * G^[4] g : ℕ) : ℝ) * (1 + S) := by
      refine (Finset.sum_le_card_nsmul (Finset.univ : Finset V.support) (fun α => ht (V.coeff α)) _
        fun α _ => hV4 α).trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      push_cast
      ring
    have w818003 : ∀ β, ht (V₁.coeff β) ≤ (G^[7] g : ℝ) * (1 + S) := by
      intro β
      refine (w788384 β).trans ((w233111.v717933.w035026 hX w149482).trans
          (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      have hu : G (n₁ + n₁ * G^[2] g) ≤ G^[6] g := by
        rw [hB 5]
        refine hG.1 ?_
        have := hg (by norm_num : 4 + 1 = 5) hn₁ w777271
        omega
      have w573381 : V.support.card * G^[4] g ≤ G^[6] g := by
        have := hg (by norm_num : 4 + 1 = 5) (w127074.trans (hmono (by norm_num))) (le_refl (G^[4] g))
        exact le_trans (by omega) (this.trans (hmono (by norm_num)))
      exact_mod_cast hg (by norm_num : 6 + 1 = 7) hu w573381
    have w147700 : ∀ β, ht (V₂.coeff β) ≤ (G^[8] g : ℝ) * (1 + S) := by
      intro β
      refine (w313138 (G^[2] g) F (Option (Fin s)) V₁ V₂ _ w439582 w736684 w708843 w818003 w533576 w333850
          β).trans
        ((w233111.v717933.w035026 (u := G (G^[2] g)) (v := G^[7] g) hX le_rfl).trans
          (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      exact_mod_cast hg (by norm_num : 7 + 1 = 8) ((hB 2).ge.trans (hmono (by norm_num))) le_rfl
    have w002413 : ((G^[8] g : ℕ) : ℝ) * (1 + S) ≤ G' g * (1 + S) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (hmono (by norm_num : 8 ≤ 9)).trans (w424931.2 g))
          (by linarith)
    intro k
    rcases k with k | α | β
    · have h1 : ht (c k) ≤ S := Finset.single_le_sum (fun k _ => w233111.v717933.w552000 (c k))
          (Finset.mem_univ k)
      have h2 : 1 ≤ G^[8] g := by
        rw [hB 7]
        exact le_trans (by omega) (w233111.v717933.v190449 hG (G^[7] g))
      have h2' : (1 : ℝ) ≤ G^[8] g := by exact_mod_cast h2
      refine le_trans ?_ w002413
      show ht (c k) ≤ _
      have := mul_le_mul_of_nonneg_right h2' (by linarith : (0 : ℝ) ≤ 1 + S)
      linarith
    · exact (hV4 α).trans ((hcast (by norm_num : 4 ≤ 8)).trans w002413)
    · exact (w147700 β).trans w002413
  · have w220495 : ∀ l ∈ (Finset.univ : Finset ι), v992012 (G^[2] g + 1)
        (C (μ l : ℤ) * X (Sum.inr l) : MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ ι) ℤ) :=
            fun l _ =>
      w408800.v483322.w450958.w248387 (w408800.v483322.w450958.w191211
          (by simpa using (hμ l).trans (w000035.trans Nat.lt_two_pow_self.le)))
          (w408800.v483322.w450958.w721313 _)
    refine w408800.v483322.w450958.w586498 ?_ (w408800.v483322.w450958.w248387
        (w408800.v483322.w450958.w903527 (w602254.2 (d + 1)) (Sum.map id e))
      (w408800.v483322.w450958.w418337 Finset.univ _ w220495))
    rw [Finset.card_univ]
    have ha4 : card ι ≤ G^[4] g := hι.trans ((w233111.v717933.w010388 hG g).trans (hmono (i := 1)
        (by norm_num)))
    have h5 := hg (by norm_num : 4 + 1 = 5) w777271 ha4
    have w911673 := hg (by norm_num : 5 + 1 = 6) (v := G^[2] g + 1 + card ι)
        (hn₂.trans (hmono (by norm_num))) (le_trans (by omega) h5)
    exact hfin (i := 6) (le_trans (by omega) w911673) (by norm_num)
  · have w223204 : d + 1 ≤ G^[2] g := hd ▸ (degreeOf_le_totalDegree V₂ none).trans w122230
    refine w233111.w135970.w069882
        (w233111.w135970.w727761
      (w233111.w135970.w982293 (D := d) w602254 (w602254.2 (d + 1))) (by omega)) ?_
    have h5 := hg (by norm_num : 4 + 1 = 5) (u := d) (by omega) hn₂
    exact hfin (i := 5) (by omega) (by norm_num)
  · exact w233111.w135970.w069882
      (w233111.w135970.w982293
          (w233111.w135970.w069882 w287275 (by omega)) w670494) w879432
  · exact fun l => w233111.w135970.w069882
        (w233111.w135970.w982293
        (w233111.w135970.w069882 (w914168 l) (by omega)) w670494) w879432

end w403962.w820376.w057328

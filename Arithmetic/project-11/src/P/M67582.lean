import P.M73091
import P.M05433

section

noncomputable section
namespace w403962.w820376.w057328
open w439130 w439130.V MvPolynomial w439130.V.w618655
open Fintype (card)

namespace w737740

def w765317 {ι κ : Type} [CommRing κ] (T : Finset ι) (q : ι → MvPolynomial ι κ) :
    Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι κ) :=
  Matrix.of fun i j => pderiv (j : ι) (q i)

theorem w084470 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Field κ] (T : Finset ι)
    (q : ι → MvPolynomial ι κ) :
    ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι κ) (MvPolynomial ι κ),
      ∀ k j : {i // i ∉ T}, D k (q j) = if k = j then (w765317 T q).det else 0 := by
  refine ⟨fun k => ∑ l, (w765317 T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ,
      fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (w765317 T q)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (w765317 T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ) (q j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  by_cases hkj : k = j
  · subst hkj
    simpa [w765317, mul_comm] using h
  · simpa [w765317, mul_comm, hkj, Ne.symm hkj] using h

theorem w137339 {ι κ K : Type} [Fintype ι] [DecidableEq ι] [Field κ] [Field K]
    [Algebra κ K]
    (T : Finset ι) (q : ι → MvPolynomial ι κ) (x : ι → K) (hx : w991101 T q x) :
    aeval x (w765317 T q).det ≠ 0 := by
  intro w557112
  set M := (w765317 T q).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← w557112, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, w961853, w573381⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → K := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [w408800.v126221.w163626.w732418 T _ fun l hl => by simp [w, hl]]
    have w731994 := congrFun w573381 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, w765317, Matrix.of_apply,
      Pi.zero_apply] at w731994
    rw [← w731994]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine w961853 (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

def w189907 {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ)
    (h : MvPolynomial (π ⊕ ι) ℤ) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr none => h
  | .inr (some t) => X (.inr t)

def w538220 {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ)
    (h : MvPolynomial (π ⊕ ι) ℤ) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) : MvPolynomial (π ⊕ ι) ℤ :=
  ∏ j, w189907 T ρ h j ^ (β j : ℕ)

theorem w640979 {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) {g D : ℕ} (hg : 1 ≤ g)
    (hρ : ∀ i, v992012 g (ρ i)) (hh : v992012 g h) (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    v992012 (card ({i // i ∉ T} ⊕ Option T) * (D * g)) (w538220 T ρ h β) := by
  have hgen : ∀ j, v992012 g (w189907 T ρ h j) := by
    rintro (i | _ | t)
    · exact hρ i
    · exact hh
    · exact w408800.v483322.w450958.w586498 hg (w408800.v483322.w450958.w721313
        _)
  have := w408800.v483322.w450958.w524220 Finset.univ
      (fun j => w189907 T ρ h j ^ (β j : ℕ)) fun j _ =>
    w408800.v483322.w450958.w586498 (Nat.mul_le_mul_right g (Nat.lt_succ_iff.1 (β j).2))
      (w408800.v483322.w450958.w266155 (hgen j) (β j : ℕ))
  simpa [w538220] using this

theorem w065925 {π ι κ : Type} [Fintype ι] [DecidableEq ι] [CommRing κ] (p : π → κ)
    (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    w408800.v126221.subst p (w538220 T ρ h β) = ∏ j, Sum.elim
        (fun i : {i // i ∉ T} => w408800.v126221.subst p (ρ i))
      (fun o : Option T => o.elim (w408800.v126221.subst p h) fun t => X (t : ι))
          j ^ (β j : ℕ) := by
  simp only [w408800.v126221.subst, w538220, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases j with i | _ | t <;> simp [w189907]

def v748800 {π J : Type} [Fintype J] [DecidableEq J] {D : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) :
    MvPolynomial (π ⊕ J) ℤ :=
  ∑ β, rename Sum.inl (y β) * ∏ j, X (Sum.inr j) ^ (β j : ℕ)

theorem w923718 {π J : Type} [Fintype J] [DecidableEq J] {D b : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) (hy : ∀ β, v992012 b (y β)) :
    v992012 (b + card J * D + card (J → Fin (D + 1))) (v748800 y) := by
  have w295639 : ∀ β : J → Fin (D + 1), v992012 (card J * D) (∏ j, X (Sum.inr j) ^ (β j : ℕ) :
      MvPolynomial (π ⊕ J) ℤ) := by
    intro β
    have := w408800.v483322.w450958.w524220 (σ := π ⊕ J) Finset.univ
        (fun j => X (Sum.inr j) ^ (β j : ℕ)) fun j _ =>
      w408800.v483322.w450958.w586498 (by simpa using Nat.lt_succ_iff.1 (β j).2)
        (w408800.v483322.w450958.w266155 (w408800.v483322.w450958.w721313 (Sum.inr
            j : π ⊕ J)) (β j : ℕ))
    simpa using this
  have := w408800.v483322.w450958.w418337 Finset.univ
    (fun β => rename Sum.inl (y β) * ∏ j, X (Sum.inr j) ^ (β j : ℕ) :
      (J → Fin (D + 1)) → MvPolynomial (π ⊕ J) ℤ)
    fun β _ => w408800.v483322.w450958.w248387
        (w408800.v483322.w450958.w903527 (hy β) _) (w295639 β)
  simpa [v748800] using this

theorem w503459 {π J κ : Type} [Fintype J] [DecidableEq J] [CommRing κ] (p : π → κ) {D : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) :
    w408800.v126221.subst p (v748800 y) =
        w408800.v126221.w163626.w220773 fun β => aeval p (y β) := by
  rw [← aeval_X_left_apply (w408800.v126221.w163626.w220773 _),
      w408800.v126221.w163626.w465967]
  simp only [v748800, map_sum, map_mul, map_prod, map_pow, w408800.v126221.subst,
      aeval_rename, aeval_X,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Algebra.smul_def]
  congr 1
  exact aeval_algebraMap_apply (MvPolynomial J κ) p (y β)

def w154686 {π N O : Type} : π ⊕ (N ⊕ O) → N ⊕ (π ⊕ O) :=
  Sum.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun o => .inr (.inr o))

def w048663 {π N O : Type} (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ) (β : N →₀ ℕ) :
    MvPolynomial (π ⊕ O) ℤ :=
  (sumAlgEquiv ℤ N (π ⊕ O) (rename w154686 V)).coeff β

theorem w621014 {π N O κ : Type} [CommRing κ] (p : π → κ)
    (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ) :
    map (aeval (Sum.elim (fun k => C (p k)) X) :
        MvPolynomial (π ⊕ O) ℤ →ₐ[ℤ] MvPolynomial O κ).toRingHom
      (sumAlgEquiv ℤ N (π ⊕ O) (rename w154686 V)) = sumAlgEquiv κ N O (w408800.v126221.subst
          p V) := by
  induction V using MvPolynomial.induction_on with
  | C a => simp [w408800.v126221.subst]
  | add P Q hP hQ =>
    simp only [w408800.v126221.subst, map_add] at hP hQ ⊢
    rw [hP, hQ]
  | mul_X P v hP =>
    simp only [w408800.v126221.subst, map_mul] at hP ⊢
    rw [hP]
    congr 1
    rcases v with k | j | o <;> simp [w154686]

theorem w047493 {π N O κ : Type} [CommRing κ] (p : π → κ)
    (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ)
    (β : N →₀ ℕ) : w408800.v126221.subst p (w048663 V β) = (sumAlgEquiv κ N O
        (w408800.v126221.subst p V)).coeff β := by
  rw [← w621014, coeff_map]
  rfl

theorem w065226 {N R ι κ : Type} [CommRing κ] (z : N → MvPolynomial ι κ)
    (s : R → MvPolynomial ι κ) (W : MvPolynomial (N ⊕ R) κ) :
    eval z (map (aeval s).toRingHom (sumAlgEquiv κ N R W)) = aeval (Sum.elim z s) W := by
  induction W using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P n hP =>
    simp only [map_mul, hP]
    congr 1
    rcases n with n | r <;> simp

theorem w763010 {ι κ K O : Type} [Fintype ι] [DecidableEq ι] [Field κ] [Field K]
    [CharZero K]
    [Algebra κ K] (T : Finset ι) (q : ι → MvPolynomial ι κ) (x : ι → K) (s : O → MvPolynomial ι κ)
    (hx : w991101 T q x) (W : MvPolynomial ({i // i ∉ T} ⊕ O) κ) (w547309 : W ≠ 0)
    (hW : aeval (Sum.elim (fun j : {i // i ∉ T} => q j) s) W = 0) :
    ∃ β, (sumAlgEquiv κ _ O W).coeff β ≠ 0 ∧
      aeval (fun o => aeval x (s o)) ((sumAlgEquiv κ _ O W).coeff β) = 0 := by
  set W' := sumAlgEquiv κ {i // i ∉ T} O W with hW'
  have w713276 : W' ≠ 0 := fun h => w547309 ((sumAlgEquiv κ _ _).injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ, w159613⟩ := W'.support.exists_min_image Finsupp.degree (support_nonempty.2 w713276)
  obtain ⟨w927134, w378662⟩ := w084470 T q
  have key := w408800.v483322.v074912.w189661 (MvPolynomial ι κ) K {i // i ∉ T}
    (aeval x).toRingHom (fun j => q j) (w765317 T q).det w927134 (map (aeval s).toRingHom W') β
    (fun j => hx.1 j j.2) (w137339 T q x hx) w378662
    (by rw [hW', w065226]; exact hW)
        (fun β' hβ' => w159613 β' (support_map_subset _ _ hβ'))
  refine ⟨β, mem_support_iff.1 hβ, ?_⟩
  rw [coeff_map] at key
  change aeval x (aeval s (W'.coeff β)) = 0 at key
  rw [← AlgHom.comp_apply, comp_aeval] at key
  exact key

theorem v022012 {a g m D : ℕ} {G G' : ℕ → ℕ} (hS : v155653 a G G') (hm : m ≤ 2 * a)
    (hD : D = ((m + 1) * (g + 1) + 1) ^ m) :
    G ((D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1))) + (m + 1) * D + (D + 1) ^ (m + 1) ≤ G' g := by
  obtain ⟨⟨hmono, w350180⟩, w571671⟩ := hS
  have w462571 : ∀ b x e, x ≤ a + b + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G b := fun b x e hx he =>
    ((Nat.pow_le_pow_left hx e).trans (Nat.pow_le_pow_right (by omega) he)).trans (w350180 b)
  have w547274 : ∀ b, 2 * b + 2 ≤ G b := fun b => by
    have := w462571 b (a + b + 2) 2 le_rfl (by nlinarith)
    nlinarith
  have hL2 : (m + 1) * (g + 1) + 1 ≤ (a + g + 2) ^ 2 := by
    have : (m + 1) * (g + 1) ≤ (2 * a + 1) * (g + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have w696391 : D ≤ G g := by
    rw [hD]
    calc ((m + 1) * (g + 1) + 1) ^ m ≤ ((a + g + 2) ^ 2) ^ m := Nat.pow_le_pow_left hL2 m
      _ = (a + g + 2) ^ (2 * m) := by rw [← pow_mul]
      _ ≤ G g := w462571 g _ _ le_rfl (by nlinarith)
  have hM1 : a + g + 2 ≤ G g := by simpa using w462571 g (a + g + 2) 1 le_rfl (by nlinarith)
  set M := G g with hM
  set L := a + M + 2 with hL
  have hD1 : D + 1 ≤ L := by omega
  have hm1 : m + 1 ≤ L := by omega
  have hg1 : g + 1 ≤ L := by omega
  have h1 : (D + 1) ^ (m + 1) ≤ L ^ (2 * a + 1) :=
    (Nat.pow_le_pow_left hD1 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (m + 1) * (D * (g + 1)) ≤ L ^ 3 := by
    calc (m + 1) * (D * (g + 1)) ≤ L * (L * L) := Nat.mul_le_mul hm1 (Nat.mul_le_mul (by omega) hg1)
      _ = L ^ 3 := by ring
  have h3 : L ^ (2 * a + 1) + L ^ 3 ≤ L ^ (2 * a + 4) := by
    have hA : L ^ (2 * a + 1) ≤ L ^ (2 * a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have hB : L ^ 3 ≤ L ^ (2 * a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    calc L ^ (2 * a + 1) + L ^ 3 ≤ 2 * L ^ (2 * a + 3) := by omega
      _ ≤ L * L ^ (2 * a + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = L ^ (2 * a + 4) := by ring
  have hg₁ : (D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1)) ≤ G M :=
    ((Nat.add_le_add h1 h2).trans h3).trans (w462571 M L _ le_rfl (by nlinarith))
  have w121071 : G M ≤ G (G M) := by have := w547274 (G M); omega
  have w740289 : (m + 1) * D ≤ (m + 1) * (D * (g + 1)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have h4 : G ((D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1))) + (m + 1) * D + (D + 1) ^ (m + 1) ≤
      G^[4] g := by
    have w688451 := hmono hg₁
    have := w547274 (G (G M))
    change _ ≤ G (G (G M))
    omega
  have w759487 : id ≤ G := fun b => by have := w547274 b; simp only [id]; omega
  exact h4.trans ((Function.monotone_iterate_of_id_le w759487 (show 4 ≤ 9 by norm_num) g).trans (w571671 g))

end w737740

open w737740 in
theorem w780657 : w422351 := by
  classical
  intro a G G' hS hK g κ K π ι _ _ _ _ _ p T ρ h x hcard hρ hh hx
  have w150613 : ∀ i, v992012 (g + 1) (ρ i) :=
      fun i => w408800.v483322.w450958.w586498 (Nat.le_succ g) (hρ i)
  have hh₀ : v992012 (g + 1) h := w408800.v483322.w450958.w586498 (Nat.le_succ g) hh
  have w513829 : card ({i // i ∉ T} ⊕ Option T) = card ι + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
    have := T.card_le_univ
    omega
  set D := ((card ι + 1) * (g + 1) + 1) ^ card ι with hD
  set n := (card ι + 1) * (D * (g + 1)) with hn
  have w700477 : ∀ β : {i // i ∉ T} ⊕ Option T → Fin (D + 1), v992012 n (w538220 T ρ h β) :=
      fun β => by
    simpa [w513829] using w640979 T ρ h (Nat.le_add_left 1 g) w150613 hh₀ β
  set A : (ι →₀ ℕ) → ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → MvPolynomial π ℤ :=
    fun m β => (w408800.v126221.w163626.w193169 (w538220 T ρ h β)).coeff
        m with hA
  have w405574 : ∀ m β, aeval p (A m β) = (w408800.v126221.subst p (w538220 T ρ h β)).coeff
      m :=
    fun m β => (w408800.v126221.w163626.v609126 _ _ _).symm
  have w725415 : card (ι → Fin (n + 1)) < card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, w513829]
    have hle : n + 1 ≤ ((card ι + 1) * (g + 1) + 1) * (D + 1) := by
      calc n + 1 ≤ (card ι + 1) * (D * (g + 1)) + ((card ι + 1) * (g + 1) + D + 1) := by omega
        _ = ((card ι + 1) * (g + 1) + 1) * (D + 1) := by ring
    calc (n + 1) ^ card ι ≤ (((card ι + 1) * (g + 1) + 1) * (D + 1)) ^ card ι :=
          Nat.pow_le_pow_left hle _
      _ = D * (D + 1) ^ card ι := by rw [mul_pow]
      _ < (D + 1) * (D + 1) ^ card ι := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D)
          (by positivity)
      _ = (D + 1) ^ (card ι + 1) := by rw [pow_succ']
  obtain ⟨a₀, ha₀, w435530⟩ := w408800.v126221.w163626.w701961
      (fun β => w408800.v126221.subst p (w538220 T ρ h β)) n
    (fun β m i
        hi => by
          rw [w408800.v126221.w163626.v609126,
              w408800.v126221.w163626.w393745 _ m i
                  ((w700477 β).1.trans_lt hi),
                          map_zero])
    w725415
  have hex : ∃ y : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → κ, y ≠ 0 ∧
      ∀ m, ∑ β, aeval p (A m β) * y β = 0 := by
    refine ⟨a₀, ha₀, fun m => ?_⟩
    have := congrArg (fun P : MvPolynomial ι κ => P.coeff m) w435530
    rw [coeff_sum] at this
    have h0 : (0 : MvPolynomial ι κ).coeff m = 0 := by simp
    rw [h0] at this
    rw [← this]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, w405574, mul_comm]
  obtain ⟨y, hyb, ⟨β₀, hβ₀⟩, w317217⟩ :=
    hK (card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) + n) κ π (ι →₀ ℕ) _ p A (Nat.le_add_right _ _)
      (fun m β => w408800.v483322.w450958.w586498 (Nat.le_add_left _ _)
          (w408800.v126221.w163626.w531472 (w700477 β) m)) hex
  have hsum : ∑ β, aeval p (y β) • w408800.v126221.subst p (w538220 T ρ h β) = 0 := by
    ext m
    rw [coeff_sum]
    refine (?_ : _ = (0 : κ)).trans (by simp)
    rw [← w317217 m]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, w405574, mul_comm]
  have w547309 : w408800.v126221.subst p (v748800 y) ≠ 0 := by
    rw [w503459]
    exact w408800.v126221.w163626.w978252
        fun h0 => hβ₀ (congrFun h0 β₀)
  have w942555 : aeval (Sum.elim (fun j : {i // i ∉ T} => w408800.v126221.subst p (ρ j))
      fun o : Option T => o.elim (w408800.v126221.subst p h) fun t =>
          X (t : ι)) (w408800.v126221.subst p (v748800 y)) = 0 := by
    rw [w503459, w408800.v126221.w163626.w465967, ← hsum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [w065925]
  obtain ⟨β, w152520, w189446⟩ := w763010 T
      (fun i => w408800.v126221.subst p (ρ i)) x _ hx _ w547309 w942555
  refine ⟨w048663 (v748800 y) β, ?_, ?_, ?_⟩
  · have w240261 := v022012 hS hcard hD
    have hb := w408800.v483322.w450958.w887712
      (w408800.v483322.w450958.w903527 (w923718 y hyb) w154686) β
    refine w408800.v483322.w450958.w586498 ?_ hb
    simp only [Fintype.card_fun, Fintype.card_fin, w513829] at w240261 ⊢
    exact w240261
  · rw [w047493]
    exact w152520
  · have w167635 :
      (fun o : Option T => o.elim (aeval x (w408800.v126221.subst p h)) fun t => x t) =
        fun o => aeval x (o.elim (w408800.v126221.subst p h) fun t => X (t : ι)) := by
      funext o
      cases o <;> simp
    rw [w047493, w167635]
    exact w189446

end w403962.w820376.w057328

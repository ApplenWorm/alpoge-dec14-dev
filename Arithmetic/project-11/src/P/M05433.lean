import P.M98243
import P.M66836
import P.M95482
import P.M41329

section

noncomputable section
namespace w403962.w408800.v126221
open w439130 w439130.V _root_.w351061 MvPolynomial w439130.V.w618655 w408800.v483322
open Fintype (card)

namespace w163626

def w193169 {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial π ℤ) :=
  sumAlgEquiv ℤ ι π (rename Sum.swap Q)

theorem w045399 {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ) :
    subst p Q = map (aeval p).toRingHom (w193169 Q) := by
  unfold subst w193169
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    simp only [map_mul, hP]
    congr 1
    rcases k with k | i <;> simp

theorem v609126 {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ)
    (m : ι →₀ ℕ) :
    (subst p Q).coeff m = aeval p ((w193169 Q).coeff m) := by
  rw [w045399, coeff_map]
  rfl

theorem w672789 {R S₁ S₂ : Type} [CommSemiring R] (V : MvPolynomial (S₁ ⊕ S₂) R)
    (β : S₁ →₀ ℕ) (γ : S₂ →₀ ℕ) :
    ((sumAlgEquiv R S₁ S₂ V).coeff β).coeff γ = V.coeff (Finsupp.sumElim β γ) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

theorem w789454 {S₁ S₂ : Type} (β : S₁ →₀ ℕ) (γ : S₂ →₀ ℕ) :
    (Finsupp.sumElim β γ).degree = β.degree + γ.degree := by
  have hsplit : Finsupp.sumElim β γ = β.mapDomain Sum.inl + γ.mapDomain Sum.inr := by
    ext (x | x) <;> simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
  rw [hsplit, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]

theorem w163841 {R S₁ S₂ : Type} [CommSemiring R]
    (V : MvPolynomial (S₁ ⊕ S₂) R)
    (β : S₁ →₀ ℕ) : ((sumAlgEquiv R S₁ S₂ V).coeff β).totalDegree ≤ V.totalDegree := by
  refine Finset.sup_le fun γ hγ => ?_
  rw [mem_support_iff, w672789] at hγ
  have hle : (Finsupp.sumElim β γ).degree ≤ V.totalDegree := le_totalDegree (mem_support_iff.2 hγ)
  rw [w789454] at hle
  change γ.degree ≤ _
  omega

theorem w393745 {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) (m : ι →₀ ℕ) (i : ι)
    (hm : Q.totalDegree < m i) : (w193169 Q).coeff m = 0 := by
  ext γ
  have key : (rename Sum.swap Q).coeff (Finsupp.sumElim m γ) = 0 := by
    by_contra h
    have h1 : (Finsupp.sumElim m γ).degree ≤ (rename Sum.swap Q).totalDegree :=
        le_totalDegree (mem_support_iff.2 h)
    have h2 := totalDegree_rename_le Sum.swap Q
    have h3 := Finsupp.le_degree (Sum.inl i) (Finsupp.sumElim m γ)
    simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h3
    omega
  simpa [w193169, v483322.w450958.w672789] using key

theorem w531472 {π ι : Type} {g : ℕ} {Q : MvPolynomial (π ⊕ ι) ℤ}
    (hQ : v992012 g Q)
    (m : ι →₀ ℕ) : v992012 g ((w193169 Q).coeff m) :=
  v483322.w450958.w887712 (v483322.w450958.w903527 hQ _) m

def w765317 {ι F : Type} [CommRing F] (T : Finset ι) (q : ι → MvPolynomial ι F) :
    Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι F) :=
  Matrix.of fun i j => pderiv (j : ι) (q i)

theorem w732418 {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]

theorem w237111 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (q : ι → MvPolynomial ι F) (x : ι → F) (hx : w991101 T q x) :
        aeval x (w765317 T q).det ≠ 0 := by
  intro w557112
  set M := (w765317 T q).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← w557112, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, w961853, w573381⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [w732418 T _ fun l hl => by simp [w, hl]]
    have w731994 := congrFun w573381 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, w765317, Matrix.of_apply,
      Pi.zero_apply] at w731994
    rw [← w731994]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine w961853 (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

theorem w084470 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (q : ι → MvPolynomial ι F) : ∃ D : {i // i ∉ T} →
      Derivation ℤ (MvPolynomial ι F) (MvPolynomial ι F), ∀ k j : {i // i ∉ T}, D k (q j) = if k =
          j then (w765317 T q).det else 0 := by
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

theorem w065226 {N R ι F : Type} [CommRing F] (z : N → MvPolynomial ι F) (e : R → ι)
    (W : MvPolynomial (N ⊕ R) F) :
    eval z (map (rename e).toRingHom (sumAlgEquiv F N R W)) =
        aeval (Sum.elim z fun r => X (e r)) W := by
  induction W using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P n hP =>
    simp only [map_mul, hP]
    congr 1
    rcases n with n | r <;> simp

def v495401 {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} (β : κ → Fin (D + 1)) : κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (β j : ℕ)

theorem w727040 {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} :
    Function.Injective (v495401 : (κ → Fin (D + 1)) → κ →₀ ℕ) := fun β β' h =>
  funext fun j => Fin.ext (by simpa [v495401] using DFunLike.congr_fun h j)

def w220773 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) :
    MvPolynomial κ F :=
  ∑ β, monomial (v495401 β) (a β)

theorem w058193 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F)
    (β : κ → Fin (D + 1)) : (w220773 a).coeff (v495401 β) = a β := by
  classical
  rw [w220773, coeff_sum, Finset.sum_eq_single β]
  · simp
  · intro β' _ hβ'
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun h => absurd (w727040 h) hβ'
  · simp

theorem w787802 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F)
    (α : κ →₀ ℕ) : (w220773 a).coeff α = 0 ∨ ∃ β, (w220773 a).coeff α = a β := by
  classical
  by_cases h : ∃ β : κ → Fin (D + 1), v495401 β = α
  · obtain ⟨β, rfl⟩ := h
    exact .inr ⟨β, w058193 a β⟩
  · refine .inl ?_
    rw [w220773, coeff_sum]
    exact Finset.sum_eq_zero fun β _ => by
      rw [coeff_monomial]
      exact ite_eq_right_iff.2 fun h' => (h ⟨β, h'⟩).elim

theorem w261220 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) : (w220773 a).totalDegree ≤ card κ * D := by
  classical
  refine (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun β _ => (totalDegree_monomial_le _ _).trans ?_)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ j, (v495401 β) j = ∑ j, (β j : ℕ) := by simp [v495401]
    _ ≤ ∑ _j : κ, D := Finset.sum_le_sum fun j _ => Nat.lt_succ_iff.1 (β j).2
    _ = card κ * D := by simp

theorem w465967 {κ F A : Type} [Fintype κ] [DecidableEq κ] [CommRing F] [CommRing A]
    [Algebra F A] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) (v : κ → A) :
    aeval v (w220773 a) = ∑ β, a β • ∏ j, v j ^ (β j : ℕ) := by
  simp [w220773, aeval_monomial, Finsupp.prod_fintype, v495401, Algebra.smul_def]

theorem w978252 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    {a : (κ → Fin (D + 1)) → F}
    (ha : a ≠ 0) : w220773 a ≠ 0 := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 ha
  intro h
  have hc := w058193 a β
  rw [h] at hc
  exact hβ (by simpa using hc.symm)

def v371670 {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr o => X (.inr (o.elim l Subtype.val))

def w958058 {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) : MvPolynomial (π ⊕ ι) ℤ :=
  ∏ j, v371670 T ρ l j ^ (β j : ℕ)

theorem w182848 {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {g D : ℕ} (hg : 1 ≤ g) (hρ : ∀ i, v992012 g (ρ i))
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    v992012 (card ({i // i ∉ T} ⊕ Option T) * (D * g)) (w958058 T ρ l β) := by
  have hgen : ∀ j, v992012 g (v371670 T ρ l j) := by
    rintro (i | o)
    · exact hρ i
    · exact v483322.w450958.w586498 hg (v483322.w450958.w721313 _)
  have := v483322.w450958.w524220 Finset.univ
      (fun j => v371670 T ρ l j ^ (β j : ℕ)) fun j _ =>
    v483322.w450958.w586498 (Nat.mul_le_mul_right g (Nat.lt_succ_iff.1 (β j).2))
      (v483322.w450958.w266155 (hgen j) (β j : ℕ))
  simpa [w958058] using this

theorem w793457 {π ι F : Type} [Fintype ι] [DecidableEq ι] [CommRing F] (p : π → F)
    (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {D : ℕ} (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    subst p (w958058 T ρ l β) = ∏ j, Sum.elim (fun i : {i // i ∉ T} => subst p (ρ i))
      (fun o : Option T => X (o.elim l Subtype.val)) j ^ (β j : ℕ) := by
  simp only [subst, w958058, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases j with i | o <;> simp [v371670]

theorem w701961 {ι E F : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [Field F]
    (ε : E → MvPolynomial ι F)
    (n : ℕ) (hε : ∀ β (m : ι →₀ ℕ) i, n < m i → (ε β).coeff m = 0)
    (hcard : card (ι → Fin (n + 1)) < card E) :
    ∃ a : E → F, a ≠ 0 ∧ ∑ β, a β • ε β = 0 := by
  classical
  set M : Matrix (ι → Fin (n + 1)) E F := Matrix.of fun m β => (ε β).coeff (v495401 m)
  have w441061 : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using hcard)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w441061
  refine ⟨a, ha0, ?_⟩
  ext m
  rw [coeff_sum]
  refine (?_ : _ = (0 : F)).trans (by simp)
  by_cases hm : ∀ i, m i ≤ n
  · have w049095 : m = v495401 fun i => (⟨m i, Nat.lt_succ_of_le (hm i)⟩ : Fin (n + 1)) := by
      ext i; simp [v495401]
    have := congrFun (LinearMap.mem_ker.1 ha) fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
    rw [w049095]
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using this
  · simp only [not_forall, not_le] at hm
    obtain ⟨i, hi⟩ := hm
    exact Finset.sum_eq_zero fun β _ => by rw [coeff_smul, hε β m i hi, smul_zero]

theorem w552000 {F : Type} [Field F] [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem w158926 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht]

theorem w338766 {π ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [NumberField F]
    (p : π → F)
    (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F) (l : ι) {D : ℕ}
    (a : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → F) (r : ℝ)
    (hx : w991101 T (fun i => subst p (ρ i)) x)
    (ha : a ≠ 0) (hr : ∀ β, ht (a β) ≤ r) (hr0 : 0 ≤ r)
    (hsum : ∑ β, a β • subst p (w958058 T ρ l β) = 0) :
    w764877 (card ({i // i ∉ T} ⊕ Option T) * D) r
        fun o : Option T => o.elim (x l) fun t =>
        x t := by
  set q : ι → MvPolynomial ι F := fun i => subst p (ρ i) with hq
  set e : Option T → ι := fun o => o.elim l Subtype.val with he
  set W := w220773 a with w591657
  have hW : aeval (Sum.elim (fun j : {i // i ∉ T} => q j) fun o => X (e o)) W = 0 := by
    rw [w591657, w465967, ← hsum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [w793457]
  set W' := sumAlgEquiv F {i // i ∉ T} (Option T) W with hW'
  have w713276 : W' ≠ 0 := fun h => w978252 ha
      ((sumAlgEquiv F _ _).injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ, w159613⟩ := W'.support.exists_min_image Finsupp.degree (support_nonempty.2 w713276)
  obtain ⟨w927134, w378662⟩ := w084470 T q
  have key := w408800.v483322.v074912.w189661 (MvPolynomial ι F) F {i // i ∉ T}
    (aeval x).toRingHom (fun j => q j) (w765317 T q).det w927134 (map (rename e).toRingHom W') β
    (fun j => hx.1 j j.2) (w237111 T q x hx) w378662
    (by rw [hW', w065226]; exact hW)
        (fun β' hβ' => w159613 β' (support_map_subset _ _ hβ'))
  refine ⟨W'.coeff β, mem_support_iff.1 hβ, ?_, fun α => ?_, ?_⟩
  · exact (w163841 W β).trans (w261220 a)
  · rw [hW', w672789]
    rcases w787802 a (Finsupp.sumElim β α) with h | ⟨β', h⟩
    · rw [h, w158926]; exact hr0
    · rw [h]; exact hr β'
  · rw [coeff_map] at key
    change aeval x (rename e (W'.coeff β)) = 0 at key
    rw [aeval_rename] at key
    have w167635 : (fun o : Option T => o.elim (x l) fun t => x t) = x ∘ e := by
      funext o
      cases o <;> rfl
    rw [← coe_aeval_eq_eval, w167635]
    exact key

end w163626
open w163626 in
theorem w900546 : w163626 := by
  classical
  intro G G' hL hK g F π ι _ _ _ _ p T ρ x hcard hρ hx l
  have hG := hL.1
  have hg1 : 1 ≤ g := (Fintype.card_pos_iff.2 ⟨l⟩).trans_le hcard
  have w513829 : card ({i // i ∉ T} ⊕ Option T) = card ι + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
    have := T.card_le_univ
    omega
  set w175595 := card ({i // i ∉ T} ⊕ Option T) with w277847
  set D := (w175595 * g + 1) ^ card ι with hD
  set n := w175595 * (D * g) with hn
  have w700477 : ∀ β : {i // i ∉ T} ⊕ Option T → Fin (D + 1), v992012 n (w958058 T ρ l β) :=
    fun β => w182848 T ρ l hg1 hρ β
  set A : (ι →₀ ℕ) → ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → MvPolynomial π ℤ :=
    fun m β => (w193169 (w958058 T ρ l β)).coeff m with hA
  have w405574 : ∀ m β, aeval p (A m β) = (subst p (w958058 T ρ l β)).coeff m :=
    fun m β => (v609126 _ _ _).symm
  have w725415 : card (ι → Fin (n + 1)) < card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hle : n + 1 ≤ (w175595 * g + 1) * (D + 1) := by
      calc n + 1 ≤ w175595 * (D * g) + (w175595 * g + D + 1) := by omega
        _ = (w175595 * g + 1) * (D + 1) := by ring
    calc (n + 1) ^ card ι ≤ ((w175595 * g + 1) * (D + 1)) ^ card ι := Nat.pow_le_pow_left hle _
      _ = D * (D + 1) ^ card ι := by rw [mul_pow]
      _ < (D + 1) * (D + 1) ^ card ι := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D)
          (by positivity)
      _ = (D + 1) ^ w175595 := by rw [w513829, pow_succ']
  obtain ⟨a₀, ha₀, w435530⟩ := w701961 (fun β => subst p (w958058 T ρ l β)) n
    (fun β m i hi => by rw [v609126, w393745 _ m i ((w700477 β).1.trans_lt hi),
                          map_zero])
    w725415
  have hex : ∃ a : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → F, a ≠ 0 ∧
      ∀ m, ∑ β, aeval p (A m β) * a β = 0 := by
    refine ⟨a₀, ha₀, fun m => ?_⟩
    have := congrArg (fun P : MvPolynomial ι F => P.coeff m) w435530
    rw [coeff_sum] at this
    have h0 : (0 : MvPolynomial ι F).coeff m = 0 := by simp
    rw [h0] at this
    rw [← this]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, w405574, mul_comm]
  set g₁ := (D + 1) ^ w175595 + n with hg₁
  obtain ⟨a, ha, w774704, w317217⟩ := hK g₁ F π (ι →₀ ℕ) _ p A
    (by simp only [Fintype.card_fun, Fintype.card_fin, hg₁]; convert Nat.le_add_right _ n using 2)
    (fun m β => v483322.w450958.w586498 (by omega) (w531472 (w700477 β) m)) hex
  have hsum : ∑ β, a β • subst p (w958058 T ρ l β) = 0 := by
    ext m
    rw [coeff_sum]
    refine (?_ : _ = (0 : F)).trans (by simp)
    rw [← w317217 m]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, w405574, mul_comm]
  have hr0 : (0 : ℝ) ≤ 1 + ∑ k, ht (p k) :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => w552000 (p k))
  obtain ⟨H, w152520, w403624, w620876, w189446⟩ :=
    w338766 p T ρ x l a _ hx ha w774704 (mul_nonneg (Nat.cast_nonneg _) hr0) hsum
  have w797496 : w175595 ≤ G^[1] g := by
    rw [w513829]
    exact hG.v707039 (i := 0) hcard hg1
  have h4 : D ≤ G^[4] g :=
    hG.v049081 (hG.v707039 (hG.v904578 w797496 (hG.w016201 1 g)) (hG.up (i := 0) hg1 (by norm_num)))
      (hG.up (i := 0) hcard (by norm_num))
  have h5 : D + 1 ≤ G^[5] g := hG.v707039 h4 (hG.up (i := 0) hg1 (by norm_num))
  have h7 : g₁ ≤ G^[7] g :=
    hG.v707039 (hG.v049081 h5 (hG.up w797496 (by norm_num)))
      (hG.v904578 (hG.up w797496 (by norm_num)) (hG.v904578 h4 (hG.w016201 4 g)))
  have w378092 : G g₁ ≤ G' g := hL.le (hG.v073861 h7) (by norm_num)
  have w795580 : w175595 * D ≤ G' g := hL.le (hG.v904578 (hG.up w797496 (by norm_num)) h4) (by norm_num)
  exact ⟨H, w152520, w403624.trans w795580,
    fun α => (w620876 α).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w378092) hr0), w189446⟩

end w403962.w408800.v126221

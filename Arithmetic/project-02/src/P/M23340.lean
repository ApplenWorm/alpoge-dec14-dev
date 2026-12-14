module
public import P.M44687

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open MvPolynomial IntermediateField

namespace w251779

section Poly
variable {σ : Type}

theorem w158961 (m : σ →₀ ℕ) (o : σ) : m o ≤ m.sum fun _ e => e := by
  classical
  by_cases h : m o = 0
  · rw [h]
    exact Nat.zero_le _
  · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 h)

theorem w174770 (m : σ →₀ ℕ) (o : σ) :
    ((m + Finsupp.single o 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem w440463 {o : σ} {p : MvPolynomial σ ℤ} {m : σ →₀ ℕ} (hm : m ∈ (pderiv o p).support) :
    p.coeff (m + Finsupp.single o 1) ≠ 0 := by
  intro h0
  apply mem_support_iff.1 hm
  rw [coeff_pderiv, h0, zero_mul]

theorem w540292 (o : σ) (p : MvPolynomial σ ℤ) : pderiv o p = 0 ↔ ∀ m ∈ p.support, m o = 0 := by
  classical
  constructor
  · intro h m hm
    by_contra hmo
    have hle : Finsupp.single o 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hmo)
    have hc : (pderiv o p).coeff (m - Finsupp.single o 1) = (0 : MvPolynomial σ ℤ).coeff (m - Finsupp.single o 1) := by
      rw [h]
    rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
    have hpos : (((m - Finsupp.single o 1 : σ →₀ ℕ) o : ℕ) : ℤ) + 1 ≠ 0 := by positivity
    exact (mem_support_iff.1 hm) ((mul_eq_zero.1 (hc.trans (by simp))).resolve_right hpos)
  · intro h
    ext m
    have hz : p.coeff (m + Finsupp.single o 1) = 0 := by
      by_contra hc
      have h' := h _ (mem_support_iff.2 hc)
      rw [Finsupp.add_apply, Finsupp.single_eq_same] at h'
      omega
    rw [coeff_pderiv, hz, zero_mul]
    simp

theorem w555441 (o : σ) (p : MvPolynomial σ ℤ) (h : pderiv o p ≠ 0) :
    (pderiv o p).totalDegree + 1 ≤ p.totalDegree := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup (pderiv o p).support
    (Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 h)) (fun s => s.sum fun _ e => e)
  have hle := le_totalDegree (mem_support_iff.2 (w440463 hm))
  rw [w174770] at hle
  rw [totalDegree, hmax]
  exact hle

theorem w585398 (o : σ) (p : MvPolynomial σ ℤ) : (pderiv o p).totalDegree ≤ p.totalDegree := by
  by_cases h : pderiv o p = 0
  · rw [h, totalDegree_zero]
    exact Nat.zero_le _
  · have := w555441 o p h
    omega

theorem w312832 (o : σ) (p : MvPolynomial σ ℤ) : w526300 (pderiv o p) ≤ p.totalDegree * w526300 p := by
  classical
  unfold w526300
  calc ∑ m ∈ (pderiv o p).support, ((pderiv o p).coeff m).natAbs
      ≤ ∑ m ∈ (pderiv o p).support, p.totalDegree * (p.coeff (m + Finsupp.single o 1)).natAbs := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hle := le_totalDegree (mem_support_iff.2 (w440463 hm))
        rw [w174770] at hle
        have hmo := w158961 m o
        rw [coeff_pderiv, Int.natAbs_mul, mul_comm]
        have habs : (((m o : ℕ) : ℤ) + 1).natAbs = m o + 1 := by
          have := Int.natAbs_of_nonneg (show (0 : ℤ) ≤ ((m o : ℕ) : ℤ) + 1 by positivity)
          omega
        rw [habs]
        exact Nat.mul_le_mul_right _ (by omega)
    _ = p.totalDegree * ∑ m ∈ (pderiv o p).support, (p.coeff (m + Finsupp.single o 1)).natAbs := by
        rw [Finset.mul_sum]
    _ ≤ p.totalDegree * ∑ m ∈ p.support, (p.coeff m).natAbs := by
        refine Nat.mul_le_mul_left _ ?_
        have w428092 := Finset.sum_map (pderiv o p).support (addRightEmbedding (Finsupp.single o 1))
          (fun m => (p.coeff m).natAbs)
        simp only [addRightEmbedding_apply] at w428092
        rw [← w428092]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _
        intro m' hm'
        obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hm'
        exact mem_support_iff.2 (w440463 hm)

theorem w047786 {X : ℕ} (hX : 2 ≤ X) (c : ℕ) : c + 1 ≤ X ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ]
    nlinarith

def w907958 (l : List σ) (p : MvPolynomial σ ℤ) : MvPolynomial σ ℤ := l.foldr (fun o q => pderiv o q) p

theorem w031575 (l : List σ) (p : MvPolynomial σ ℤ) (h : w907958 l p ≠ 0) :
    (w907958 l p).totalDegree + l.length ≤ p.totalDegree ∧
      w526300 (w907958 l p) ≤ p.totalDegree ^ l.length * w526300 p := by
  induction l with
  | nil => simp [w907958]
  | cons o l ih =>
    have h' : pderiv o (w907958 l p) ≠ 0 := h
    have hq : w907958 l p ≠ 0 := by
      intro h0
      apply h'
      rw [h0, map_zero]
    obtain ⟨h1, h2⟩ := ih hq
    have h3 := w555441 o _ h'
    have h4 := w312832 o (w907958 l p)
    refine ⟨?_, ?_⟩
    · show (pderiv o (w907958 l p)).totalDegree + (l.length + 1) ≤ _
      omega
    · show w526300 (pderiv o (w907958 l p)) ≤ p.totalDegree ^ (l.length + 1) * w526300 p
      calc w526300 (pderiv o (w907958 l p)) ≤ (w907958 l p).totalDegree * w526300 (w907958 l p) := h4
        _ ≤ p.totalDegree * (p.totalDegree ^ l.length * w526300 p) := Nat.mul_le_mul (by omega) h2
        _ = p.totalDegree ^ (l.length + 1) * w526300 p := by ring

theorem w711844 {X c : ℕ} (hX : 2 ≤ X) {p : MvPolynomial σ ℤ} (hp : v721114 X c p) (l : List σ)
    (h : w907958 l p ≠ 0) : v721114 X (c * c + c) (w907958 l p) := by
  obtain ⟨h1, h2⟩ := w031575 l p h
  obtain ⟨hd, hn⟩ := hp
  have hlen : l.length ≤ c := by omega
  refine ⟨by nlinarith, ?_⟩
  have w562137 := w047786 hX c
  calc w526300 (w907958 l p) ≤ p.totalDegree ^ l.length * w526300 p := h2
    _ ≤ (c + 1) ^ c * X ^ c := by
        refine Nat.mul_le_mul ?_ hn
        calc p.totalDegree ^ l.length ≤ (c + 1) ^ l.length := Nat.pow_le_pow_left (by omega) _
          _ ≤ (c + 1) ^ c := Nat.pow_le_pow_right (Nat.succ_pos c) hlen
    _ ≤ (X ^ c) ^ c * X ^ c := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left w562137 c)
    _ = X ^ (c * c + c) := by rw [← pow_mul, ← pow_add]

theorem w316383 (o : σ) (p : MvPolynomial σ ℤ) (hp : ∀ m ∈ p.support, m o = 0)
    (l : List σ) : ∀ m ∈ (w907958 l p).support, m o = 0 := by
  induction l with
  | nil => exact hp
  | cons o' l ih =>
    intro m hm
    have hm' : m ∈ (pderiv o' (w907958 l p)).support := hm
    have h := ih _ (mem_support_iff.2 (w440463 hm'))
    rw [Finsupp.add_apply] at h
    omega

theorem w843727 {R : Type} [CommRing R] (u : σ → R) (p : MvPolynomial σ ℤ) (hp : p ≠ 0)
    (hu : aeval u p = 0) : ∃ l : List σ, w907958 l p ≠ 0 ∧ aeval u (w907958 l p) = 0 ∧
      ∀ o, aeval u (pderiv o (w907958 l p)) = 0 → pderiv o (w907958 l p) = 0 := by
  classical
  have hex : ∃ n, ∃ l : List σ, w907958 l p ≠ 0 ∧ aeval u (w907958 l p) = 0 ∧
      (w907958 l p).totalDegree = n := ⟨_, [], hp, hu, rfl⟩
  obtain ⟨l, w308160, hlu, hln⟩ := Nat.find_spec hex
  refine ⟨l, w308160, hlu, fun o ho => ?_⟩
  by_contra w713276
  have hlt := w555441 o _ w713276
  exact Nat.find_min hex (m := (pderiv o (w907958 l p)).totalDegree) (by omega) ⟨o :: l, w713276, ho, rfl⟩

end Poly

section Jacobian

theorem w033993 (w784561 : v389074) {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    {s : ℕ} (D : Fin s → Derivation ℤ K K) (u : ι → K) (e : Fin s → ι) (he : Function.Injective e)
    (Q : MvPolynomial ι ℤ) (hQ : Q ≠ 0) (w659561 : aeval u Q = 0)
    (hout : ∀ o, o ∉ Set.range e → pderiv o Q = 0) :
    (Matrix.of fun a i => D i (u (e a))).det = 0 := by
  classical
  obtain ⟨l, w308160, hlu, w159613⟩ := w843727 u Q hQ w659561
  have w559697 : ∀ o, o ∉ Set.range e → pderiv o (w907958 l Q) = 0 := fun o ho =>
    (w540292 o _).2 (w316383 o Q ((w540292 o Q).1 (hout o ho)) l)
  have w264725 : ∃ a, aeval u (pderiv (e a) (w907958 l Q)) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hz : ∀ o, pderiv o (w907958 l Q) = 0 := by
      intro o
      by_cases ho : o ∈ Set.range e
      · obtain ⟨a, rfl⟩ := ho
        exact w159613 _ (hno a)
      · exact w559697 o ho
    have hsupp : ∀ m ∈ (w907958 l Q).support, m = 0 := fun m hm =>
      Finsupp.ext fun o => (w540292 o _).1 (hz o) m hm
    have hR : w907958 l Q = C ((w907958 l Q).coeff 0) := by
      rw [← totalDegree_eq_zero_iff_eq_C]
      apply Nat.eq_zero_of_le_zero
      rw [totalDegree]
      apply Finset.sup_le
      intro m hm
      rw [hsupp m hm]
      simp
    have hc0 : (w907958 l Q).coeff 0 ≠ 0 := fun h0 => w308160 (by rw [hR, h0, map_zero])
    apply hc0
    have h := hlu
    rw [hR, aeval_C, eq_intCast] at h
    exact_mod_cast h
  obtain ⟨a₀, ha₀⟩ := w264725
  apply Matrix.exists_vecMul_eq_zero_iff.1
  refine ⟨fun a => aeval u (pderiv (e a) (w907958 l Q)), fun h => ha₀ (congrFun h a₀), ?_⟩
  funext i
  have w652731 := w784561 K ι (D i) u (w907958 l Q)
  rw [hlu, map_zero] at w652731
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
  calc ∑ a, aeval u (pderiv (e a) (w907958 l Q)) * D i (u (e a))
      = ∑ o ∈ Finset.univ.image e, aeval u (pderiv o (w907958 l Q)) * D i (u o) :=
        by rw [Finset.sum_image fun a _ b _ h => he h]
    _ = ∑ o, aeval u (pderiv o (w907958 l Q)) * D i (u o) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun o _ ho => ?_
        have hno : o ∉ Set.range e := fun ⟨a, ha⟩ => ho (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
        rw [w559697 o hno, map_zero, zero_mul]
    _ = 0 := w652731.symm

theorem w588648 (w784561 : v389074) {K : Type} [Field K] [CharZero K] {s : ℕ}
    (D : Fin s → Derivation ℤ K K) (v : Option (Fin s) → K) (j : Fin s)
    (h1 : (Matrix.of fun a i => D i (v (some a))).det ≠ 0)
    (h2 : (Matrix.of fun a i => D i (Function.update (fun i => v (some i)) j (v none) a)).det ≠ 0)
    {X c : ℕ} (hX : 2 ≤ X) (P₀ : MvPolynomial (Option (Fin s)) ℤ) (hP₀ : P₀ ≠ 0) (hs : v721114 X c P₀)
    (w573381 : aeval v P₀ = 0) :
    ∃ P, v721114 X (c * c + c) P ∧ aeval v P = 0 ∧ aeval v (pderiv none P) ≠ 0 ∧
      aeval v (pderiv (some j) P) ≠ 0 := by
  classical
  obtain ⟨l, w308160, hlv, w159613⟩ := w843727 v P₀ hP₀ w573381
  refine ⟨_, w711844 hX hs l w308160, hlv, fun h => h1 ?_, fun h => h2 ?_⟩
  · refine w033993 w784561 D v some (Option.some_injective _) _ w308160 hlv fun o ho => ?_
    cases o with
    | none => exact w159613 none h
    | some k => exact absurd ⟨k, rfl⟩ ho
  · let e : Fin s → Option (Fin s) := fun k => if k = j then none else some k
    have he : Function.Injective e := by
      intro k k' hk
      simp only [e] at hk
      split_ifs at hk with h₁ h₂ <;> simp_all
    have w557112 := w033993 w784561 D v e he _ w308160 hlv fun o ho => by
      cases o with
      | none => exact absurd ⟨j, by simp [e]⟩ ho
      | some k =>
        by_cases hk : k = j
        · subst hk
          exact w159613 _ h
        · exact absurd ⟨k, by simp [e, hk]⟩ ho
    convert w557112 using 3
    ext a i
    simp only [Matrix.of_apply, Function.update_apply, e]
    split_ifs <;> rfl

end Jacobian

end w251779

end w439130.w966260.w930355

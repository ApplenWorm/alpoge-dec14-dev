module
public import P.M69832

@[expose] public section

noncomputable section

namespace w439130.w611278.w808686

open MvPolynomial w439130.V.w618655 w439130.w364882 w439130.v587466 w439130.w611278 Fintype
open scoped Nat TensorProduct

variable {g M : ℕ}

private theorem w733234 {σ : Type} {b b' : ℕ} (h : b ≤ b') {P : MvPolynomial σ ℤ} (hP : v992012 b P) :
    v992012 b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w525111 {σ : Type} {b : ℕ} (hb : 1 ≤ b) (l : σ) : v992012 b (X l : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X l).le.trans hb, ?_⟩
  simp [support_X, Nat.one_le_two_pow]

private theorem w824403 {σ : Type} (b : ℕ) : v992012 b (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, support_C]
  simp [Nat.one_le_two_pow]

private theorem w892698 {σ : Type} {b b' : ℕ} (N : ℕ) {P : MvPolynomial σ ℤ} (hP : v992012 b P)
    (hb : b ≤ b') (hN : N * 2 ^ b ≤ 2 ^ b') : v992012 b' (C (N : ℤ) * P) := by
  refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hP.1.trans hb), ?_⟩
  calc ∑ a ∈ (C (N : ℤ) * P).support, ((C (N : ℤ) * P).coeff a).natAbs
      = ∑ a ∈ P.support, ((C (N : ℤ) * P).coeff a).natAbs := by
        refine Finset.sum_subset (fun a ha => ?_) (fun a _ ha => ?_)
        · rw [mem_support_iff, coeff_C_mul] at ha
          rw [mem_support_iff]
          exact right_ne_zero_of_mul ha
        · rw [notMem_support_iff.1 ha, Int.natAbs_zero]
    _ = N * ∑ a ∈ P.support, (P.coeff a).natAbs := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [coeff_C_mul, Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ N * 2 ^ b := Nat.mul_le_mul_left _ hP.2
    _ ≤ 2 ^ b' := hN

private theorem w077248 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {b b' : ℕ} (h : b ≤ b')
    (hx : w854558 b y x) : w854558 b' y x := by
  obtain ⟨H, hH, w954584, w708344⟩ := hx
  exact ⟨H, hH, w733234 h w954584, w708344⟩

private theorem w131568 (n : ℕ) : n ! ≤ 2 ^ n ^ 2 :=
  calc n ! ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
    _ = 2 ^ n ^ 2 := by rw [← pow_mul, sq]

private theorem w258673 (T : w651927 g M) (P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 P) = aeval (fun l => w223371 T (.inl l)) P := by
  rw [T.w643107]
  refine DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := (w369683 g).comp T.ρ)
    (g := (aeval (fun l => w223371 T (.inl l)) : MvPolynomial _ ℤ →ₐ[ℤ] w660187 g).toRingHom)
    (fun n => ?_) (fun l => ?_)) P
  · simp
  · show w369683 g (T.ρ (X l)) = aeval (fun l => w223371 T (.inl l)) (X l)
    rw [aeval_X]
    rfl

theorem w928969 {G : ℕ → ℕ} (hG : w767388 G) (hT : w247482 G) {s : ℕ} (T : w651927 g M)
    (hs : w284411 T s) {N : ℕ} (hN : 0 < N) (w679712 : N ∣ (G s)!)
    {F : w558219 T.cone.w708171 (w660187 g) g} (hF : T.w505523 N F)
    (w721131 : ∀ a, ∃ c, F.coord a = w907575 M c) (hcard : card F.w069212 ≤ s) (i : F.Open)
    (c : F.w069212) :
    ∃ (τ : Type) (_ : Fintype τ) (y : τ → w660187 g) (hy : AlgebraicIndependent ℚ y) (ι : Type) (_ : Fintype ι)
      (w : ι → w660187 g) (π : MvPolynomial ι ℤ →+* w667821 (v108557 (w660187 g) (F.den i)) F.coord c),
      (w198150.mk (w660187 g) τ y hy).w889322 (G (2 * G s ^ 2)) w ∧ Function.Surjective π ∧
      RingHom.ker π = v064536 w ∧
      ∀ a, ∃ l, (π (X l) : w660187 g) = F.coord a / F.coord c ∧ w l ≠ 0 := by
  classical
  obtain ⟨τ, _, y, hy, hτ, w144120, hsize⟩ := hs.sized
  have w495136 := hT.1.1.2.1
  have hsG : s < G s := (Nat.lt_pow_self (by omega : 1 < s + 2)).trans_le (hG.2 s) |>.trans_le' (by omega)
  have w834989 : G s ≤ G s ^ 2 := Nat.le_self_pow two_ne_zero _
  have w718680 : s ≤ 2 * G s ^ 2 := by omega
  have hb1 : 1 ≤ 2 * G s ^ 2 := by omega
  have hbG : 2 * G s ^ 2 ≤ G (2 * G s ^ 2) :=
    ((Nat.lt_pow_self (by omega : 1 < 2 * G s ^ 2 + 2)).trans_le (hG.2 _)).le.trans' (by omega)
  have hN' : N * 2 ^ s ≤ 2 ^ (2 * G s ^ 2) :=
    calc N * 2 ^ s ≤ 2 ^ G s ^ 2 * 2 ^ s :=
          Nat.mul_le_mul_right _ ((Nat.le_of_dvd (Nat.factorial_pos _) w679712).trans (w131568 _))
      _ = 2 ^ (G s ^ 2 + s) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (2 * G s ^ 2) := Nat.pow_le_pow_right two_pos (by omega)
  let E : w198150 := w198150.mk (w660187 g) τ y hy
  let u : T.cone.θ ⊕ T.cone.η → w660187 g := fun l => w223371 T (.inl l)
  let A := v108557 (w660187 g) (F.den i)
  let w : (T.cone.θ ⊕ T.cone.η) ⊕ Option F.w069212 → w660187 g :=
    Sum.elim u fun o => o.elim (algebraMap T.cone.w708171 (w660187 g) (F.den i))⁻¹
      fun a => F.coord a / F.coord c
  have hu : ∀ l, w854558 (2 * G s ^ 2) y (u l) := fun l => w077248 w718680 (hsize (.inl l))
  have hfc : ∀ a, w854558 (2 * G s ^ 2) y (w907575 M a) := fun a =>
    w077248 w718680 (hsize (.inr a))
  have hden : algebraMap T.cone.w708171 (w660187 g) (F.den i) ≠ 0 :=
    (map_ne_zero_iff _ T.v598205).2 (hF.den_eq i ▸ T.v983474 hN _)
  have w939467 : w854558 (G (2 * G s ^ 2)) y (algebraMap T.cone.w708171 (w660187 g) (F.den i))⁻¹ := by
    refine (w495136 E (2 * G s ^ 2) _).1 u _ hu ?_
    refine ⟨1, C (N : ℤ) * T.ch (hF.w131944 i), w824403 _,
      w892698 N (hs.w382262.2.2.1 _) w718680 hN', ?_, ?_⟩
    · rw [← w258673, ← w651927.v796865, ← hF.den_eq]
      exact hden
    · rw [← w258673, ← w651927.v796865, ← hF.den_eq, map_one]
      exact mul_inv_cancel₀ hden
  have w944257 : ∀ a, w854558 (G (2 * G s ^ 2)) y (F.coord a / F.coord c) := fun a => by
    obtain ⟨w032096, hca⟩ := w721131 a
    obtain ⟨cc, hcc⟩ := w721131 c
    refine (w495136 E (2 * G s ^ 2) _).1 (w907575 M) _ hfc ?_
    refine ⟨X w032096, X cc, w525111 hb1 _, w525111 hb1 _, ?_, ?_⟩
    · rw [aeval_X, ← hcc]
      exact F.w867504 c
    · rw [aeval_X, aeval_X, ← hca, ← hcc]
      exact mul_div_cancel₀ _ (F.w867504 c)
  have hR : ∀ r : T.cone.w708171, algebraMap T.cone.w708171 (w660187 g) r ∈ w667821 A F.coord c := fun r =>
    (w667821 A F.coord c).algebraMap_mem (algebraMap T.cone.w708171 A r)
  have hinv : (algebraMap T.cone.w708171 (w660187 g) (F.den i))⁻¹ ∈ w667821 A F.coord c :=
    (w667821 A F.coord c).algebraMap_mem (⟨_, Algebra.subset_adjoin rfl⟩ : A)
  have hw : ∀ l, w l ∈ w667821 A F.coord c := by
    rintro (l | _ | a)
    · exact hR (T.cone.w353766 (X l))
    · exact hinv
    · exact Algebra.subset_adjoin ⟨a, rfl⟩
  have hmem : ∀ p : MvPolynomial _ ℤ, aeval w p ∈ w667821 A F.coord c := fun p => by
    induction p using MvPolynomial.induction_on with
    | C n => simp
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p l hp => simpa using mul_mem hp (hw l)
  have w753572 : ∀ r : T.cone.w708171, algebraMap T.cone.w708171 (w660187 g) r ∈
      (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] w660187 g).range := fun r => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact (AlgHom.mem_range _).2 ⟨rename Sum.inl P, by rw [aeval_rename]; exact (w258673 T P).symm⟩
  have hA : ∀ x : A, (x : w660187 g) ∈ (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] w660187 g).range := by
    rintro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      exact (AlgHom.mem_range _).2 ⟨X (.inr none), by rw [aeval_X]; exact hx.symm⟩
    | algebraMap r => exact w753572 r
    | add x z _ _ hx hz => exact add_mem hx hz
    | mul x z _ _ hx hz => exact mul_mem hx hz
  have hsurj : ∀ x ∈ w667821 A F.coord c, x ∈ (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] w660187 g).range := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact (AlgHom.mem_range _).2 ⟨X (.inr (some a)), by rw [aeval_X]; rfl⟩
    | algebraMap a => exact hA a
    | add x z _ _ hx hz => exact add_mem hx hz
    | mul x z _ _ hx hz => exact mul_mem hx hz
  refine ⟨τ, inferInstance, y, hy, _, inferInstance, w,
    (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] w660187 g).toRingHom.codRestrict (w667821 A F.coord c) hmem,
    ⟨hτ.trans (hsG.le.trans (hG.1 w718680)), ?_, ?_⟩, ?_, ?_, fun a => ⟨.inr (some a), ?_, ?_⟩⟩
  · have w003476 : card (T.cone.θ ⊕ T.cone.η) ≤ s := by
      refine le_trans ?_ w144120
      rw [card_sum (α := T.cone.θ ⊕ T.cone.η)]
      exact Nat.le_add_right _ _
    rw [card_sum, card_option]
    omega
  · rintro (l | _ | a)
    · exact w077248 (hsG.le.trans (hG.1 w718680)) (hsize (.inl l))
    · exact w939467
    · exact w944257 a
  · rintro ⟨x, hx⟩
    obtain ⟨p, hp⟩ := hsurj x hx
    exact ⟨p, Subtype.ext hp⟩
  · ext p
    rw [RingHom.mem_ker, RingHom.mem_ker, ← Subtype.coe_inj]
    rfl
  · show aeval w (X _) = _
    rw [aeval_X]
    rfl
  · exact div_ne_zero (F.w867504 a) (F.w867504 c)

end w439130.w611278.w808686

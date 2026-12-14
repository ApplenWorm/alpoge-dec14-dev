import P.M83051
import P.M32220

namespace w439130.w902588

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

private theorem w988728 {M : Type} [AddCommGroup M] [Module k M] (s : Set M)
    (h0 : (0 : M) ∈ s) (w081924 : ∀ a b, a ∈ s → b ∈ s → a + b ∈ s)
    (w239453 : ∀ (c : k) a, a ∈ s → c • a ∈ s) (x : M) : x ∈ Submodule.span k s ↔ x ∈ s := by
  let p : Submodule k M :=
    { carrier := s
      add_mem' := fun ha hb => w081924 _ _ ha hb
      zero_mem' := h0
      smul_mem' := fun c _ hx => w239453 c _ hx }
  exact ⟨fun hx => (Submodule.span_le (p := p)).mpr subset_rfl hx,
    fun hx => Submodule.subset_span hx⟩

private theorem w731728 (hM : w458836) (hA : w290944) (hC : w620385) (α : w877358 k F → F) :
    α ∈ w165370 k F ↔ {P : w877358 k F | ¬ P.v494659 0 (α P)}.Finite := by
  unfold w165370
  refine w988728 _ ?_ ?_ ?_ α
  · exact Set.finite_empty.subset fun P hP => hP (P.w919951 0)
  · intro a b ha hb
    refine (Set.Finite.union ha hb).subset fun P hP => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.add_apply] at hP ⊢
    by_contra h
    push Not at h
    exact hP (hA k F P 0 _ _ h.1 h.2)
  · intro c a ha
    refine Set.Finite.subset ha fun P hP => ?_
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, Algebra.smul_def] at hP ⊢
    intro h
    exact hP (by simpa using P.w058150 hM (P.w133803 hC c) h)

private theorem w675510 (hM : w458836) (hA : w290944) (hC : w620385) (E : v211053 k F)
    (α : w877358 k F → F) : α ∈ w119155 E ↔ ∀ P : w877358 k F, P.v494659 (-(E P)) (α P) := by
  unfold w119155
  refine w988728 _ ?_ ?_ ?_ α
  · simp only [Set.mem_ofPred_eq, Pi.zero_apply]
    exact fun P => P.w919951 _
  · intro a b ha hb
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
    exact fun P => hA k F P _ _ _ (ha P) (hb P)
  · intro c a ha
    simp only [Set.mem_ofPred_eq, Algebra.smul_def] at ha ⊢
    exact fun P => by simpa using P.w058150 hM (P.w133803 hC c) (ha P)

private theorem w152558 (hM : w458836) (hA : w290944) (hC : w620385) (D : v211053 k F)
    {α : w877358 k F → F} (h : ∀ P : w877358 k F, P.v494659 (-(D P)) (α P)) : α ∈ w165370 k F := by
  rw [w731728 hM hA hC]
  refine D.support.finite_toSet.subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq] at hP
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  intro hD
  exact hP (by simpa [hD] using h P)

private theorem w573161 (hM : w458836) (hA : w290944) (hC : w620385) (D : v211053 k F)
    {q : F} (hq : ∀ P : w877358 k F, P.v494659 (-(D P)) q) {α : w877358 k F → F} (hα : α ∈ w165370 k F) :
    (fun P => q * α P) ∈ w165370 k F := by
  rw [w731728 hM hA hC] at hα ⊢
  refine (Set.Finite.union hα D.support.finite_toSet).subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff] at hP ⊢
  by_contra h
  push Not at h
  exact hP (by simpa [h.2] using P.w058150 hM (hq P) h.1)

private theorem v511997 (hC : w620385) (P : w877358 k F) : P.val (1 : F) = 1 := by
  have h : ∃ c : k, P.v494659 1 (1 - algebraMap k F c) := ⟨1, Or.inl (by simp)⟩
  unfold w877358.val
  split_ifs
  have hc := Classical.choose_spec h
  generalize Classical.choose h = c at hc ⊢
  rw [← map_one (algebraMap k F), ← map_sub] at hc
  exact (sub_eq_zero.mp (P.w493646 hC hc)).symm

private theorem w635165 (hK : w742985) (hM : w458836) (hA : w290944) (Φ : Frame k F)
    (P : w877358 k F) {z : F} (hz : P.v121985 z = 1) : Φ.D z ≠ 0 := by
  intro hDz
  have hx : Φ.x ≠ 0 := by
    intro h
    have h1 := Φ.hD
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have w333658 : z ≠ 0 := by
    intro h
    rw [h, P.v511322] at hz
    exact absurd hz (by norm_num)
  obtain ⟨N, hN2, w374197⟩ : ∃ N : ℕ, 2 ≤ N ∧ 2 ≤ (N : ℤ) + P.v121985 Φ.x :=
    ⟨(2 - P.v121985 Φ.x).toNat + 2, by omega, by omega⟩
  have w503105 : 2 ≤ P.v121985 (z ^ N * Φ.x) := by
    rw [hM k F P _ _ (pow_ne_zero _ w333658) hx, P.v182947 hM w333658, hz]
    omega
  have w833805 : z + z ^ N * Φ.x ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_left h, P.v755959 hM] at hz
    omega
  have hzw : P.v121985 (z + z ^ N * Φ.x) = 1 := by
    have h1 : P.v494659 1 (z + z ^ N * Φ.x) :=
      hA k F P 1 _ _ (Or.inr hz.ge) (Or.inr (by omega))
    have w860464 := (P.w428718 w833805).mp h1
    by_contra w713276
    have h2 : P.v494659 2 (z + z ^ N * Φ.x - z ^ N * Φ.x) :=
      P.w305260 hM hA (Or.inr (by omega)) (Or.inr w503105)
    rw [add_sub_cancel_right, P.w428718 w333658] at h2
    omega
  have hD : Φ.D (z + z ^ N * Φ.x) = z ^ N := by
    rw [map_add, hDz, zero_add, Derivation.leibniz, Derivation.leibniz_pow, hDz, Φ.hD]
    simp
  have e1 := hK k F Φ P z hz
  have e2 := hK k F Φ P _ hzw
  rw [hDz, P.v511322] at e1
  rw [hD, P.v182947 hM w333658, hz] at e2
  omega

private theorem w957349 (hI : w312677) (w908336 : w246001) : Nonempty (w877358 k F) := by
  by_contra w713276
  rw [not_nonempty_iff] at w713276
  have htop : w169090 k (0 : v211053 k F) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    rw [hI k F]
    intro P
    exact w713276.elim P
  have hfin : FiniteDimensional k (⊤ : Submodule k F) := htop ▸ w908336 k F 0
  have : FiniteDimensional k F := Module.Finite.equiv Submodule.topEquiv
  obtain ⟨x, hx, -⟩ := w030724.w059386 (k := k) (F := F)
  exact hx (Algebra.IsAlgebraic.isAlgebraic x)

private theorem w204445 (w575570 : v610620) (w221479 : w099021) (w511750 : w551222) (hI : w312677)
    (w908336 : w246001) (hRS : w185374) (hK : w742985) (hM : w458836) (hA : w290944) (hC : w620385)
    (hP : w478370) (Φ : Frame k F) (E : v211053 k F) :
    w249839 k E = Module.finrank k (w169090 k (Φ.K - E)) := by
  obtain ⟨γ, hγ⟩ := w221479 k F
  have : FiniteDimensional k (w377109 k E) := (hγ E).1
  have : FiniteDimensional k (w169090 k (Φ.K - E)) := w908336 k F _
  obtain ⟨lam, w605702, hdiag⟩ := w511750 k F Φ
  have hL : ∀ q : F, q ∈ w169090 k (Φ.K - E) → ∀ P : w877358 k F, P.v494659 (-((Φ.K - E) P)) q :=
    fun q hq => (hI k F _ q).mp hq
  have w075212 : ∀ q : F, q ∈ w169090 k (Φ.K - E) → ∀ a : w877358 k F → F, ∀ P : w877358 k F,
      P.v494659 (-(E P)) (a P) → P.v494659 (-(Φ.K P)) (q * a P) := by
    intro q hq a P ha
    have h := P.w058150 hM (hL q hq P) ha
    rwa [Finsupp.sub_apply, show -(Φ.K P - E P) + -(E P) = -(Φ.K P) by ring] at h
  let C : w169090 k (Φ.K - E) →ₗ[k] w165370 k F →ₗ[k] k :=
    LinearMap.mk₂ k (fun q α => lam (fun P => (q : F) * (α : w877358 k F → F) P))
      (fun q₁ q₂ α => by rw [← map_add]; congr 1; ext P; simp [add_mul])
      (fun c q α => by rw [← map_smul]; congr 1; ext P; simp [Algebra.smul_def, mul_assoc])
      (fun q α₁ α₂ => by rw [← map_add]; congr 1; ext P; simp [mul_add])
      (fun c q α => by rw [← map_smul]; congr 1; ext P; simp [Algebra.smul_def, mul_left_comm])
  have w824074 : ∀ q α, C q α = lam (fun P => (q : F) * (α : w877358 k F → F) P) := fun _ _ => rfl
  have w441061 : Submodule.comap (w165370 k F).subtype (w119155 E ⊔ v930599 k F) ≤ LinearMap.ker C.flip := by
    intro α hα
    rw [LinearMap.mem_ker]
    ext q
    rw [LinearMap.flip_apply, w824074, LinearMap.zero_apply]
    rw [Submodule.mem_comap, Submodule.mem_sup] at hα
    obtain ⟨y, hy, d, hd, w590547⟩ := hα
    have hsplit : (fun P => (q : F) * (α : w877358 k F → F) P) =
        (fun P => (q : F) * y P) + (fun P => (q : F) * d P) := by
      rw [Submodule.subtype_apply] at w590547
      ext P
      rw [← w590547]
      simp [mul_add]
    rw [hsplit, map_add]
    have hy' := (w675510 hM hA hC E y).mp hy
    have h1 : lam (fun P => (q : F) * y P) = 0 := by
      rw [w605702 _ (w152558 hM hA hC Φ.K fun P => w075212 q q.2 y P (hy' P)) ∅
        (fun P _ => w075212 q q.2 y P (hy' P)), Finset.sum_empty]
    have h2 : lam (fun P => (q : F) * d P) = 0 := by
      apply hdiag
      obtain ⟨f, rfl⟩ := hd
      exact ⟨(q : F) * f, by ext P; simp⟩
    rw [h1, h2, add_zero]
  have w759481 : LinearMap.ker C.flip ≤ Submodule.comap (w165370 k F).subtype (w119155 E ⊔ v930599 k F) := by
    intro α hα
    rw [LinearMap.mem_ker] at hα
    have hα0 : ∀ q : w169090 k (Φ.K - E), lam (fun P => (q : F) * (α : w877358 k F → F) P) = 0 :=
      fun q => by rw [← w824074, ← LinearMap.flip_apply, hα, LinearMap.zero_apply]
    set a : w877358 k F → F := (α : w877358 k F → F) with w112074
    have ha : a ∈ w165370 k F := α.2
    have hT : {P : w877358 k F | ¬ P.v494659 (-(E P)) (a P)}.Finite := by
      refine (Set.Finite.union ((w731728 hM hA hC a).mp ha) E.support.finite_toSet).subset
        fun P hP => ?_
      simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff] at hP ⊢
      by_contra h
      push Not at h
      exact hP (by simpa [h.2] using h.1)
    have hout : ∀ P ∉ hT.toFinset, P.v494659 (-(E P)) (a P) := by
      intro P hP
      by_contra h
      exact hP ((Set.Finite.mem_toFinset hT).mpr h)
    have hRE : Φ.R 1 (-E) = w169090 k (Φ.K - E) := by
      unfold Frame.R
      rw [one_smul, sub_eq_add_neg]
    obtain ⟨f, w296595, w888781⟩ := (w575570 k F Φ E hT.toFinset a).mpr (by
      intro q hq
      rw [hRE] at hq
      have h := w605702 _ (w573161 hM hA hC _ (hL q hq) ha) hT.toFinset
        (fun P hP => w075212 q hq a P (hout P hP))
      rw [hα0 ⟨q, hq⟩] at h
      rw [h]
      exact Finset.sum_congr rfl fun P _ => by rw [mul_comm])
    rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_sup]
    refine ⟨a - fun _ => f, (w675510 hM hA hC E _).mpr fun P => ?_, fun _ => f, ⟨f, rfl⟩,
      sub_add_cancel _ _⟩
    rw [Pi.sub_apply]
    by_cases hP : P ∈ hT.toFinset
    · have h := P.w621548 hM (w296595 P hP)
      rwa [neg_sub] at h
    · exact P.w305260 hM hA (hout P hP) (w888781 P hP)
  let Ψ := (Submodule.comap (w165370 k F).subtype (w119155 E ⊔ v930599 k F)).liftQ C.flip w441061
  have w681845 : ∀ α q, Ψ (Submodule.Quotient.mk α) q = C q α := fun _ _ => rfl
  have hΨ : Function.Injective Ψ :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ w759481)
  have hB : Function.Injective Ψ.flip := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    by_contra w190203
    have w363424 : (q : F) ≠ 0 := fun h => w190203 (Subtype.ext h)
    obtain ⟨P⟩ := w957349 (k := k) (F := F) hI w908336
    have hz := P.w768506 hP
    have w333658 : P.v901826 ≠ 0 := P.w211839 hP
    have hDz := w635165 hK hM hA Φ P hz
    let α₀ : w877358 k F → F := fun Q => if Q = P then Φ.D P.v901826 / (P.v901826 * q) else 0
    have hα₀ : α₀ ∈ w165370 k F := by
      rw [w731728 hM hA hC]
      refine (Set.finite_singleton P).subset fun Q hQ => ?_
      by_contra w713276
      have hne' : Q ≠ P := Set.mem_singleton_iff.not.mp w713276
      simp only [Set.mem_ofPred_eq, α₀, hne', ↓reduceIte] at hQ
      exact hQ (Q.w919951 0)
    have w107972 := LinearMap.congr_fun hq (Submodule.Quotient.mk ⟨α₀, hα₀⟩)
    rw [LinearMap.flip_apply, w681845, w824074, LinearMap.zero_apply] at w107972
    have hsum := w605702 _ (w573161 hM hA hC _ (hL q q.2) hα₀) {P} (fun Q hQ => by
      rw [Finset.mem_singleton] at hQ
      simp only [α₀, hQ, ↓reduceIte, mul_zero]
      exact Q.w919951 _)
    rw [Finset.sum_singleton] at hsum
    have hqa : (q : F) * α₀ P = Φ.D P.v901826 / P.v901826 := by
      simp only [α₀, ↓reduceIte]
      field_simp
    have w112245 : P.v494659 (-(Φ.K P) - 1) (Φ.D P.v901826 / P.v901826) := by
      right
      rw [P.w620740 hM hDz w333658, hz, hK k F Φ P _ hz]
      omega
    have w313712 : Φ.D P.v901826 / P.v901826 * P.v901826 / Φ.D P.v901826 = 1 := by
      field_simp
    rw [hqa, hRS k F Φ P _ _ hz w112245, w313712, v511997 hC P] at hsum
    exact one_ne_zero (hsum.symm.trans w107972)
  have h1 := LinearMap.finrank_le_finrank_of_injective hΨ
  have h2 := LinearMap.finrank_le_finrank_of_injective hB
  have e1 : Module.finrank k (w169090 k (Φ.K - E) →ₗ[k] k) = Module.finrank k (w169090 k (Φ.K - E)) :=
    Subspace.dual_finrank_eq
  have e2 : Module.finrank k (w377109 k E →ₗ[k] k) = Module.finrank k (w377109 k E) :=
    Subspace.dual_finrank_eq
  unfold w249839
  exact le_antisymm (h1.trans e1.le) (h2.trans e2.le)

theorem w149439 : w099065 := by
  intro w575570 w221479 w511750 hI w908336 w298096 w424505 hRS hK w101974 hM hA hC w870281 hP k F _ _ _ _ Φ E
  exact w204445 w575570 w221479 w511750 hI w908336 hRS hK hM hA hC hP Φ E

end w439130.w902588

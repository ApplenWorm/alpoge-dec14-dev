import P.M06217
import P.M85140

noncomputable section

namespace w439130.w902588.v262029

open Module
open scoped NNReal Classical

theorem w364845 (hC : w325526) {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K] (E : v211053 k K)
    (hE : 2 * (w236986 k K : ℤ) ≤ E.v957260) (P Q : w877358 k K) :
    ∃ u ∈ w169090 k E, u ≠ 0 ∧ P.v121985 u = -E P ∧ Q.v121985 u = -E Q := by
  have ex : ∀ R, ∃ u ∈ w169090 k E, u ∉ w169090 k (E - Finsupp.single R 1) := fun R => SetLike.not_le_iff_exists.mp fun h => by
    have := hC.w581873 k K (E - Finsupp.single R 1)
    have h1 := Submodule.finrank_mono h
    have h2 := hC.w905596 k K E R hE
    omega
  have w875373 : ∀ R, ∀ u ∈ w169090 k E, u ∉ w169090 k (E - Finsupp.single R 1) → u ≠ 0 ∧ R.v121985 u = -E R := fun R u h1 h2 => by
    have u0 : u ≠ 0 := fun h => h2 (h ▸ zero_mem _)
    rw [hC.w335429] at h1 h2
    refine ⟨u0, not_not.mp fun h => h2 fun T => .inr ?_⟩
    have := (h1 T).resolve_left u0
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs with e
    · subst e
      omega
    · omega
  obtain ⟨u, u1, w780697⟩ := ex P
  obtain ⟨v, v1, v2⟩ := ex Q
  by_cases h1 : u ∈ w169090 k (E - Finsupp.single Q 1)
  swap
  · exact ⟨u, u1, (w875373 P u u1 w780697).1, (w875373 P u u1 w780697).2, (w875373 Q u u1 h1).2⟩
  by_cases h2 : v ∈ w169090 k (E - Finsupp.single P 1)
  swap
  · exact ⟨v, v1, (w875373 Q v v1 v2).1, (w875373 P v v1 h2).2, (w875373 Q v v1 v2).2⟩
  have h3 := w875373 P _ (add_mem u1 v1) fun h => w780697 ((Submodule.add_mem_iff_left _ h2).mp h)
  exact ⟨_, add_mem u1 v1, h3.1, h3.2, (w875373 Q _ (add_mem u1 v1) fun h => v2 ((Submodule.add_mem_iff_right _ h1).mp h)).2⟩

theorem v894845 (hC : w325526) (hK : w784177) (rr : w527604) {L : Type} [Field L] (S : w753444 L) (conn : S.w591428)
    (α : S.w931005) (hα : α ∉ S.v259673) (k : ℤ) (hk : 1 ≤ k) (E₀ : ∀ i, v211053 L (S.K i))
    (h0 : ∀ i P, E₀ i P = if α = ⟨i, P⟩ then k else 0) : 2 * (finrank L (S.w380327 1 E₀) : ℤ) ≤ ∑ i, S.d i + 2 * k := by
  obtain ⟨-, w144888, ge, -, -, mem, -⟩ := hK L S
  obtain ⟨Q, w087246, w105579⟩ : ∃ Q : ∀ i, w877358 L (S.K i), (∀ i, ⟨i, Q i⟩ ∉ S.v259673) ∧ Q α.1 = α.2 := by
    choose Q hQ using fun i => (S.w883876 hC.w807625 i).nonempty
    refine ⟨Function.update Q α.1 α.2, fun i => ?_, Function.update_self ..⟩
    rcases eq_or_ne i α.1 with rfl | h
    · rwa [Function.update_self]
    · rw [Function.update_of_ne h]
      exact hQ i
  let E : ∀ i, v211053 L (S.K i) := fun i => Finsupp.single (Q i) (if i = α.1 then k else 1)
  have w010739 : ∀ β ∈ S.v259673, β.2 ≠ Q β.1 := fun β hβ h => w087246 β.1 (h ▸ hβ)
  have e1 : ∀ β ∈ S.v259673, E β.1 β.2 = 0 := fun β hβ => Finsupp.single_eq_of_ne (w010739 β hβ)
  have e0 : ∀ β ∈ S.v259673, E₀ β.1 β.2 = 0 := fun β hβ => (h0 _ _).trans (if_neg fun h : α = β => hα (h ▸ hβ))
  have dg : ∀ i, (E i).v957260 = if i = α.1 then k else 1 := fun i => Finsupp.sum_single_index rfl
  obtain ⟨fin, rk⟩ := rr L S 1 E ∅ e1 (fun _ h => h.elim) (fun _ _ h => h.elim) fun i _ => by
    rw [dg]
    split_ifs <;> omega
  have R : ∀ (D : ∀ i, v211053 L (S.K i)) i f, f ∈ (S.X i).R 1 ((1 : ℤ) • S.w426872 i + D i) ↔
      ∀ P : w877358 L (S.K i), P.v494659 (-(P.v121985 (S.gen ⟨i, P⟩) + D i P)) f := fun D i f => by
    rw [Frame.R, hC.w335429]
    exact forall_congr' fun P => by rw [(ge ⟨i, P⟩).2]; simp [add_assoc]
  let γ : ∀ i, S.K i := fun i => S.gen ⟨i, Q i⟩ * (Q i).v901826
  have w586492 : ∀ i, γ i ≠ 0 := fun i => mul_ne_zero (ge ⟨i, Q i⟩).1 ((Q i).w211839 hC.w477299)
  have g1 : ∀ i, (Q i).v121985 (γ i) = (Q i).v121985 (S.gen ⟨i, Q i⟩) + 1 := fun i => by
    rw [hC.w633397 _ _ _ _ _ (ge ⟨i, Q i⟩).1 ((Q i).w211839 hC.w477299), (Q i).w768506 hC.w477299]
  have reg : ∀ (D : ∀ i, v211053 L (S.K i)) i f, f ∈ (S.X i).R 1 ((1 : ℤ) • S.w426872 i + D i) →
      (Q i).v494659 (1 - D i (Q i)) (f * γ i) := fun D i f h => by
    convert (Q i).w058150 hC.w633397 ((R D i f).mp h (Q i)) (.inr (g1 i).ge) using 1
    ring
  have w383460 : ∀ (j : {i // i ≠ α.1}) f, f ∈ (S.X j).R 1 ((1 : ℤ) • S.w426872 j + E j) → (Q j).v494659 0 (f * γ j) :=
    fun j f h => by simpa [E, j.2] using reg E j f h
  let Φ : S.w380327 1 E →ₗ[L] ({i // i ≠ α.1} → L) :=
    { toFun := fun q j => (Q j).val (q.1 j * γ j)
      map_add' := fun q q' => funext fun j => (congrArg _ (add_mul _ _ _)).trans
        ((Q j).v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (w383460 j _ (((mem 1 E _ e1).mp q.2).1 j))
          (w383460 j _ (((mem 1 E _ e1).mp q'.2).1 j)))
      map_smul' := fun c q => funext fun j => (congrArg _ (smul_mul_assoc _ _ _)).trans
        ((Q j).v210575 hC c (w383460 j _ (((mem 1 E _ e1).mp q.2).1 j))) }
  let e : S.ι → {i // i ≠ α.1} → L := fun i j => if j.1 = i then 1 else 0
  have z : ∀ {i} (P : w877358 L (S.K i)), P.val (0 : S.K i) = 0 := fun P =>
    (P.v089108 hC (.inl rfl)).mpr (.inl rfl)
  have U : ∀ β ∈ S.v259673, ∃ (u : ∀ i, S.K i) (a : L), (∀ i, u i ∈ (S.X i).R 1 ((1 : ℤ) • S.w426872 i + E i)) ∧
      (∀ δ ∈ S.v259673, δ.2.val (u δ.1 * S.gen δ) = if δ = β then 1 else 0) ∧ a ≠ 0 ∧
        ∀ j : {i // i ≠ α.1}, (Q j).val (u j * γ j) = a * e β.1 j := by
    rintro ⟨i, P⟩ hβ
    have ne : P ≠ Q i := w010739 _ hβ
    obtain ⟨u, u1, u0, w780697, w991243⟩ := w364845 hC ((S.X i).K + Finsupp.single P 1 + Finsupp.single (Q i) 1) (by
      rw [v211053.w763942, v211053.w763942, hC.w350606, v211053.v957260, v211053.v957260, Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      omega) P (Q i)
    have u4 := fun T => ((hC.w335429 _ _ _ _).mp u1 T).resolve_left u0
    have w674759 : ∀ T : w877358 L (S.K i), T.v121985 (S.gen ⟨i, T⟩) = (S.X i).K T + if ⟨i, T⟩ ∈ S.v259673 then 1 else 0 :=
      fun T => (ge ⟨i, T⟩).2.trans (by rw [w144888])
    have w817884 := fun T : w877358 L (S.K i) => hC.w633397 _ _ T _ _ u0 (ge ⟨i, T⟩).1
    simp only [Finsupp.add_apply, Finsupp.single_apply, ne, ne.symm, if_true, if_false] at w780697 w991243 u4
    have p0 : P.v121985 (u * S.gen ⟨i, P⟩) = 0 := by rw [w817884, w674759, if_pos hβ]; omega
    have p1 := (P.v385516 hC (mul_ne_zero u0 (ge ⟨i, P⟩).1) (.inr p0.ge)).mpr p0
    have w575353 : (Q i).v121985 (u * γ i) = 0 := by rw [hC.w633397 _ _ _ _ _ u0 (w586492 i), g1, w674759, if_neg (w087246 i)]; omega
    refine ⟨Pi.single i ((P.val (u * S.gen ⟨i, P⟩))⁻¹ • u), _, fun j => ?_, ?_, mul_ne_zero (inv_ne_zero p1)
      (((Q i).v385516 hC (mul_ne_zero u0 (w586492 i)) (.inr w575353.ge)).mpr w575353), ?_⟩
    · rcases eq_or_ne j i with rfl | h
      swap
      · exact Pi.single_eq_of_ne (M := S.K) h _ ▸ zero_mem _
      rw [Pi.single_eq_same]
      refine Submodule.smul_mem _ _ ((R E j u).mpr fun T => .inr (le_trans ?_ (u4 T)))
      have : P = T → (⟨j, T⟩ : S.w931005) ∈ S.v259673 := fun h => h ▸ hβ
      simp only [w674759, E, Finsupp.single_apply]
      split_ifs <;> first | omega | tauto
    · rintro ⟨j, T⟩ hδ
      rcases eq_or_ne j i with rfl | h
      swap
      · rw [Pi.single_eq_of_ne (M := S.K) h, zero_mul, z, if_neg fun e => h (congrArg Sigma.fst e)]
      rw [Pi.single_eq_same, smul_mul_assoc]
      rcases eq_or_ne P T with rfl | h
      · rw [if_pos rfl, P.v210575 hC _ (.inr p0.ge), inv_mul_cancel₀ p1]
      · have t1 := u4 T
        have t2 := w817884 T
        rw [if_neg h, if_neg (w010739 _ hδ).symm] at t1
        rw [w674759, if_pos hδ] at t2
        rw [if_neg fun e : (⟨j, T⟩ : S.w931005) = ⟨j, P⟩ => h (eq_of_heq (Sigma.mk.inj e).2).symm,
          T.v210575 hC _ (.inr (by omega)),
          (T.v089108 hC (.inr (by omega))).mpr (.inr (by omega)), mul_zero]
    · rintro ⟨j, hj⟩
      rcases eq_or_ne j i with rfl | h
      · simp only [e, Pi.single_eq_same, if_true, mul_one, smul_mul_assoc]
        exact (Q j).v210575 hC _ (.inr w575353.ge)
      · simp only [e, Pi.single_eq_of_ne (M := S.K) h, zero_mul, z, if_neg h, mul_zero]
  have all := conn {i | e i ∈ LinearMap.range Φ}
    ⟨α.1, 0, (map_zero Φ).trans (funext fun j => (if_neg j.2).symm)⟩ fun β h => by
      by_cases hβ : β ∈ S.v259673
      swap
      · rwa [S.w104225.mp hβ]
      obtain ⟨u, a, u1, w780697, -, w991243⟩ := U β hβ
      obtain ⟨v, c, v1, v2, c0, v3⟩ := U _ (S.w093545.mpr hβ)
      have w057762 : ∀ {w : ∀ i, S.K i}, (∀ i, w i ∈ (S.X i).R 1 ((1 : ℤ) • S.w426872 i + E i)) → ∀ δ ∈ S.v259673,
          δ.2.v494659 0 (w δ.1 * S.gen δ) := fun h δ hδ => by
        simpa [e1 δ hδ] using δ.2.w058150 hC.w633397 ((R E _ _).mp (h δ.1) δ.2) (.inr (le_refl (δ.2.v121985 (S.gen δ))))
      have w356495 : ∀ δ ∈ S.v259673, δ.2.val ((u - v) δ.1 * S.gen δ ^ (1 : ℤ)) =
          (if δ = β then 1 else 0) - if δ = S.w224517 β then 1 else 0 := fun δ hδ => by
        rw [zpow_one, Pi.sub_apply, sub_mul, δ.2.v701206 hC (w057762 u1 δ hδ) (w057762 v1 δ hδ), w780697 δ hδ, v2 δ hδ]
      have m : u - v ∈ S.w380327 1 E := (mem 1 E _ e1).mpr ⟨fun i => sub_mem (u1 i) (v1 i), fun δ hδ => by
        rw [w356495 δ hδ, w356495 _ (S.w093545.mpr hδ)]
        simp [S.w818513.eq_iff, S.w372907.eq_iff, @eq_comm _ δ (S.w224517 β)]⟩
      refine ((LinearMap.range Φ).smul_mem_iff (x := e (S.w224517 β).1) c0).mp ?_
      convert sub_mem (Submodule.smul_mem _ a h) (LinearMap.mem_range_self Φ ⟨_, m⟩) using 1
      funext j
      change c * _ = a * _ - (Q j).val ((u j - v j) * γ j)
      rw [sub_mul, (Q j).v701206 hC (w383460 j _ (u1 j)) (w383460 j _ (v1 j)), w991243, v3, sub_sub_cancel]
  have top : LinearMap.range Φ = ⊤ := eq_top_iff.mpr fun f _ => by
    rw [pi_eq_sum_univ' f]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    rw [show Pi.single j 1 = e j.1 from funext fun i => by simp [e, Subtype.val_inj, Pi.single_apply]]
    exact Set.eq_univ_iff_forall.mp all j.1
  have le : S.w380327 1 E₀ ≤ (LinearMap.ker Φ).map (S.w380327 1 E).subtype := fun q hq => by
    obtain ⟨h1, h2⟩ := (mem 1 E₀ q e0).mp hq
    have m : q ∈ S.w380327 1 E := (mem 1 E q e1).mpr ⟨fun i => (R E i _).mpr fun P =>
      P.w826404 ?_ ((R E₀ i _).mp (h1 i) P), h2⟩
    · refine ⟨⟨q, m⟩, funext fun j => ?_, rfl⟩
      have := reg E₀ j _ (h1 j)
      rw [h0, if_neg fun h => j.2 (congrArg Sigma.fst h).symm, sub_zero] at this
      exact ((Q j).v089108 hC ((Q j).w826404 zero_le_one this)).mpr this
    · rw [h0]
      split_ifs with h
      · subst h
        simp [E, show Q i = P from w105579]
      · simp only [E, Finsupp.single_apply]
        split_ifs <;> omega
  have f1 := (Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _)
  have f2 := Φ.finrank_range_add_finrank_ker
  rw [top, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_subtype] at f2
  simp only [dg, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const, nsmul_one] at rk
  rw [Finset.card_eq_one.mpr ⟨α.1, by ext; simp⟩, one_smul] at rk
  simp only [ne_eq] at f2
  omega

theorem w066418 : w325526 → w792033 → w738162 → w527604 → v381901 → v262029.w294616 := by
  intro hC hK hF rr w833363 L Ω F _ _ _ _ _ _ t hB hg X b S M hM x hx k hk
  refine ((hF L Ω F t hB hg X b S M hM).2.2.2.2 1 _ fun y hy => ?_).2 ?_
  · rwa [not_not.mp fun h => hy (Finsupp.single_eq_of_ne h)]
  have h1 := v894845 hC hK.skel rr S (w833363 L Ω F t hB hg X b S M hM) _ hx k hk (M.push (Finsupp.single x k))
    fun i P => (M.w483589 _ i P).trans (Finsupp.sum_single_index (ite_self _))
  have h2 := hC.w263489 Ω F X ((1 : ℤ) • X.K + Finsupp.single x k)
  rw [v211053.w763942, v211053.w276862, hC.w350606, v211053.v957260, Finsupp.sum_single_index rfl] at h2
  rw [hK.degree L Ω F t hB X b S M hM.pre] at h1
  rw [Frame.R]
  omega

end w439130.w902588.v262029

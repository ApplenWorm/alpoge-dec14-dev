import P.M14858
import P.M54676

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

theorem w652028 : w265860 := by
  intro hC hS hB hF L _ S w093986
  obtain ⟨hd, hcu, hgen, w965006, w357076, w114966, -⟩ := hS L S
  have mem : ∀ i E y, y ∈ (S.X i).R 2 E ↔ ∀ P : w877358 L (S.K i), P.v494659 (-(2 * (S.X i).K P + E P)) y := fun i E y => by
    simp [Frame.R, hC.w335429 L _ _ y]
  have w986290 : ∀ i P, S.w426872 i P = 0 ∨ S.w426872 i P = 1 := fun i P => by rw [hcu]; split_ifs <;> simp
  have c1 : ∀ β ∈ S.v259673, S.w426872 β.1 β.2 = 1 := fun β h => by rw [hcu, if_pos h]
  have sh : ∀ β ∈ S.v259673, ∀ n y, β.2.v494659 n (y * S.gen β ^ (2 : ℤ)) ↔ β.2.v494659 (n - (2 * (S.X β.1).K β.2 + 2)) y := by
    intro β h n y
    rcases eq_or_ne y 0 with rfl | h0
    · simp [w877358.v494659]
    have w586492 := zpow_ne_zero 2 (hgen β).1
    rw [β.2.w428718 h0, β.2.w428718 (mul_ne_zero h0 w586492), hC.w633397 _ _ _ _ _ h0 w586492,
      β.2.w674486 hC.w633397 (hgen β).1, (hgen β).2, c1 β h]
    omega
  let U : Submodule L (∀ i, S.K i) := .pi Set.univ fun i => (S.X i).R 2 ((2 : ℤ) • S.w426872 i)
  have reg : ∀ q ∈ U, ∀ β ∈ S.v259673, β.2.v494659 0 (q β.1 * S.gen β ^ (2 : ℤ)) := fun q hq β h => by
    rw [sh β h]
    simpa [c1 β h] using (mem _ _ _).1 (hq β.1 trivial) β.2
  obtain ⟨r, hr⟩ : ∃ r : (∀ i, S.K i) →ₗ[L] (S.w931005 → L), ∀ q ∈ U, ∀ β ∈ S.v259673,
      r q β = β.2.val (q β.1 * S.gen β ^ (2 : ℤ)) := by
    obtain ⟨r, hr⟩ := LinearMap.exists_extend (p := U) (V' := S.w931005 → L)
      ⟨⟨fun q β => if β ∈ S.v259673 then β.2.val (q.1 β.1 * S.gen β ^ (2 : ℤ)) else 0, fun q q' => funext fun β => by
        rw [Pi.add_apply]
        split_ifs with h
        · rw [← β.2.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (reg _ q.2 β h) (reg _ q'.2 β h), ← add_mul]
          rfl
        · rw [add_zero]⟩, fun c q => funext fun β => by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs with h
        · rw [← β.2.v210575 hC c (reg _ q.2 β h), ← smul_mul_assoc]
          rfl
        · rw [mul_zero]⟩
    exact ⟨r, fun q hq β h => (congrFun (LinearMap.congr_fun hr ⟨q, hq⟩) β).trans (if_pos h)⟩
  have sec : ∀ q, q ∈ S.w380327 2 0 ↔ q ∈ U ∧ ∀ β ∈ S.v259673, r q β = r q (S.w224517 β) := fun q => by
    rw [w114966 2 0 q fun _ _ => rfl]
    simp only [Pi.zero_apply, add_zero, show (-1 : L) ^ (2 : ℤ) = 1 by norm_num, one_mul]
    refine ⟨fun h => ⟨fun i _ => h.1 i, fun β hβ => ?_⟩, fun h => ⟨fun i => h.1 i trivial, fun β hβ => ?_⟩⟩
    · rw [hr q (fun i _ => h.1 i) β hβ, hr q (fun i _ => h.1 i) _ (S.w093545.2 hβ), h.2 β hβ]
    · rw [← hr q h.1 β hβ, ← hr q h.1 _ (S.w093545.2 hβ), h.2 β hβ]
  have zero : ∀ q ∈ U, ∀ β ∈ S.v259673, r q β = 0 ↔ β.2.v494659 (-(2 * (S.X β.1).K β.2 + 1)) (q β.1) := fun q hq β h => by
    rw [hr q hq β h, β.2.v089108 hC (reg q hq β h), sh β h]
    congr! 1
    ring
  have w939442 : ∀ i (E : v211053 L (S.K i)), (∀ P, E P ≤ 2 * S.w426872 i P) → ∀ y ∈ (S.X i).R 2 E, Pi.single i y ∈ U ∧
      ∀ γ ∈ S.v259673, (∀ P, γ = ⟨i, P⟩ → E P ≤ 1) → r (Pi.single i y) γ = 0 := fun i E hE y hy => by
    have hU : Pi.single i y ∈ U := fun j _ => by
      rcases eq_or_ne j i with rfl | h
      · rw [Pi.single_eq_same]
        exact (mem _ _ _).2 fun P => P.w826404 (by simpa using hE P) ((mem _ _ _).1 hy P)
      · rw [Pi.single_eq_of_ne h]
        exact zero_mem _
    refine ⟨hU, fun ⟨j, P⟩ hγ h => (zero _ hU _ hγ).2 ?_⟩
    rcases eq_or_ne j i with rfl | h'
    · rw [Pi.single_eq_same]
      exact P.w826404 (by simpa using h P rfl) ((mem _ _ _).1 hy P)
    · rw [Pi.single_eq_of_ne h']
      exact .inl rfl
  have g2 : ∀ β ∈ S.v259673, S.gen β ^ (2 : ℤ) = (β.2.v901826 / (S.X β.1).D β.2.v901826) ^ 2 := fun β h => by
    rw [w753444.gen, if_pos h, zpow_ofNat]
  have hn : ∀ β ∈ S.w076362, β ∈ S.v259673 := fun β h => (mem_filter.1 h).1
  have hf := fun β h => w965006 β (hn β h) ((w357076 w093986 β (hn β h)).2 h).1
  have hfe := fun β h => ((w357076 w093986 β (hn β h)).2 h).2
  have one : ∀ β ∈ S.w076362, ∃ q ∈ U, ∀ γ ∈ S.v259673, r q γ = if γ = β then 1 else 0 := fun ⟨i, P⟩ h => by
    have h1 := c1 _ (hn _ h)
    obtain ⟨y, w223984, y2⟩ := hF L _ (S.X i) (S.w426872 i) (w986290 i) (mem_filter.1 h).2 P h1
    obtain ⟨s1, s2⟩ := w939442 i _ (fun Q => by
      rcases eq_or_ne Q P with rfl | h
      · simp [show S.w426872 i Q = 1 from h1]
      · rcases w986290 i Q with c | c <;> simp [c, h]) y w223984
    refine ⟨_, s1, fun γ hγ => ?_⟩
    split_ifs with e
    · rw [e, hr _ s1 _ (hn _ h), g2 _ (hn _ h), Pi.single_eq_same, y2]
    · refine s2 γ hγ fun Q hQ => ?_
      have : Q ≠ P := fun h => e (h ▸ hQ)
      rcases w986290 i Q with c | c <;> simp [c, this]
  have w059037 : ∀ β ∈ S.w076362, (∀ q ∈ U, r q (S.w224517 β) = r q (S.w224517 (S.w278090 β))) ∧
      ∃ q ∈ U, ∀ γ ∈ S.v259673, r q γ = if γ = S.w224517 β ∨ γ = S.w224517 (S.w278090 β) then 1 else 0 := fun β h => by
    obtain ⟨a1, a2, -, w560602⟩ := hf β h
    have n1 := S.w093545.2 (hn β h)
    have w570428 := S.w093545.2 a1
    have hw := (w560602 _ w570428).2 (.inr rfl)
    have d0 := (w093986.2 _ n1).2 (by rw [S.w460929]; exact (mem_filter.1 h).2)
    have ne : S.w224517 β ≠ S.w224517 (S.w278090 β) := fun h => a2 (S.w818513 h).symm
    generalize S.w224517 β = A, S.w224517 (S.w278090 β) = B at *
    obtain ⟨w, P⟩ := A
    obtain ⟨w', Q⟩ := B
    obtain rfl : w' = w := hw
    have ne' : P ≠ Q := fun h => ne (h ▸ rfl)
    obtain ⟨y, w223984, y2, w501625⟩ := (hB L _ (S.X w') P Q ((w093986.1 _).2 d0) ne').2
    have e : Finsupp.single P 2 + Finsupp.single Q 2 = (2 : ℤ) • S.w426872 w' := Finsupp.ext fun R => by
      have : ⟨w', R⟩ ∈ S.v259673 ↔ R = P ∨ R = Q :=
        ⟨fun h => by simpa using (w560602 _ h).1 rfl, by rintro (rfl | rfl) <;> assumption⟩
      rw [Finsupp.add_apply, Finsupp.smul_apply, hcu, if_congr this rfl rfl]
      by_cases h1 : R = P
      · simp [h1, ne']
      · by_cases h2 : R = Q
        · simp [h2, ne'.symm]
        · simp [h1, h2]
    rw [e] at w223984
    obtain ⟨s1, s2⟩ := w939442 w' _ (fun _ => le_rfl) y (w223984 ▸ Submodule.mem_span_singleton_self y)
    have r1 := reg _ s1 _ n1
    have r2 := reg _ s1 _ w570428
    rw [← g2 _ n1] at y2
    rw [← g2 _ w570428] at w501625
    rw [Pi.single_eq_same] at r1 r2
    refine ⟨fun q hq => ?_, _, s1, fun γ hγ => ?_⟩
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (w223984.le (hq w' trivial))
      rw [hr q hq _ n1, hr q hq _ w570428, ← hc, smul_mul_assoc, smul_mul_assoc, P.v210575 hC c r1, Q.v210575 hC c r2,
        y2, w501625]
    · split_ifs with e
      · rcases e with rfl | rfl <;> rwa [hr _ s1 _ hγ, Pi.single_eq_same]
      · exact s2 γ hγ fun R hR => (e ((w560602 γ hγ).1 (by rw [hR]))).elim
  let f : (∀ i, S.K i) →ₗ[L] (S.w931005 → L) := .pi fun β => if β ∈ S.w076362 then .proj β ∘ₗ r else 0
  have w621253 : ∀ q β, f q β = if β ∈ S.w076362 then r q β else 0 := fun q β => by
    rw [LinearMap.pi_apply]
    split_ifs <;> rfl
  refine ⟨f, fun q hq β => ?_, le_antisymm ?_ (iSup_le ?_), le_antisymm ?_ (Submodule.span_le.2 ?_),
    fun i hi => ?_⟩
  · rw [w621253]
    exact if_ctx_congr Iff.rfl (fun h => hr q ((sec q).1 hq).1 β (hn β h)) fun _ => rfl
  · rintro q ⟨h1, h2⟩
    obtain ⟨u, m⟩ := (sec q).1 h1
    have w617143 : ∀ β ∈ S.w076362, r q β = 0 := fun β h => by simpa [w621253, h] using congrFun (LinearMap.mem_ker.1 h2) β
    rw [← univ_sum_single q]
    refine sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨q i, (mem _ _ _).2 fun P => ?_, rfl⟩
    by_cases h : ⟨i, P⟩ ∈ S.v259673
    · rw [c1 _ h]
      refine (zero q u _ h).1 ((em _).elim (w617143 _) fun h' => (m _ h).trans (w617143 _ ?_))
      exact by_contra fun h'' => h' ((w357076 w093986 _ h).1.2 h'')
    · simpa [hcu, h] using (mem _ _ _).1 (u i trivial) P
  · rintro i _ ⟨y, hy, rfl⟩
    obtain ⟨s1, s2⟩ := w939442 i _ (fun P => by have := w986290 i P; omega) y hy
    have w624511 := fun γ hγ => s2 γ hγ fun P _ => by have := w986290 i P; omega
    refine ⟨(sec _).2 ⟨s1, fun β h => (w624511 β h).trans (w624511 _ (S.w093545.2 h)).symm⟩, funext fun β => ?_⟩
    exact (w621253 _ β).trans (ite_eq_right_iff.2 fun h => w624511 β (hn β h))
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨u, m⟩ := (sec q).1 hq
    have := (S.w482450 S.pos.some).w734117
    have e1 : ∑ β ∈ S.w076362, r q β • Pi.single β (1 : L) = f q := funext fun γ => by
      simp [w621253, Finset.sum_apply, Pi.single_apply]
    have e2 : ∑ β ∈ S.w076362, r q β • Pi.single (S.w278090 β) (1 : L) = f q := by
      rw [← e1]
      exact sum_nbij' S.w278090 S.w278090 hfe hfe (fun β h => (hf β h).2.2.1) (fun β h => (hf β h).2.2.1) fun β h => by
        rw [m β (hn β h), (w059037 β h).1 q u, ← m _ (hf β h).1]
    rw [← Submodule.smul_mem_iff _ (two_ne_zero (α := L)), two_smul]
    nth_rw 1 [← e1]
    rw [← e2, ← sum_add_distrib]
    refine sum_mem fun β h => ?_
    rw [← smul_add]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, h, by congr!⟩)
  · rintro _ ⟨β, h, rfl⟩
    obtain ⟨w087246, u1, r1⟩ := one β h
    obtain ⟨w105579, w780697, r2⟩ := one _ (hfe β h)
    obtain ⟨w358612, w991243, w080042⟩ := (w059037 β h).2
    have ne := (hf β h).2.1
    have sp : ∀ γ A B : S.w931005, B ≠ A →
        (if γ = A ∨ γ = B then (1 : L) else 0) = (if γ = A then 1 else 0) + if γ = B then 1 else 0 := by
      intro γ A B h
      by_cases h1 : γ = A
      · simp [h1, h.symm]
      · simp [h1]
    refine ⟨w087246 + w105579 + w358612, (sec _).2 ⟨add_mem (add_mem u1 w780697) w991243, fun γ hγ => ?_⟩, funext fun γ => ?_⟩
    · have h' := S.w093545.2 hγ
      have w169351 : ∀ A, S.w224517 γ = A ↔ γ = S.w224517 A := fun A => S.w372907.eq_iff
      simp only [map_add, Pi.add_apply, r1 _ hγ, r2 _ hγ, w080042 _ hγ, r1 _ h', r2 _ h', w080042 _ h', w169351, S.w460929,
        sp _ _ _ ne, sp _ _ _ (S.w818513.ne ne)]
      ring
    · rw [w621253]
      split_ifs with hγ
      · have w802905 : γ ≠ S.w224517 β := fun e => (w357076 w093986 β (hn β h)).1.1 h (e ▸ hγ)
        have w538570 : γ ≠ S.w224517 (S.w278090 β) := fun e => (w357076 w093986 _ (hf β h).1).1.1 (hfe β h) (e ▸ hγ)
        simp [r1 _ (hn _ hγ), r2 _ (hn _ hγ), w080042 _ (hn _ hγ), w802905, w538570, Pi.single_apply]
        congr!
      · have w802905 : γ ≠ β := fun e => hγ (e ▸ h)
        have w538570 : γ ≠ S.w278090 β := fun e => hγ (e ▸ hfe β h)
        simp [w802905, w538570]
  · have w586492 := (w093986.1 i).2 hi
    rw [w753444.d, v211053.w763942, hC.w350606, w586492] at hi
    rw [v804236, Frame.R, hC.w171880 _ _ _ (by rw [v211053.w763942, v211053.w276862, hC.w350606, w586492]; omega),
      Submodule.map_bot]

end w439130.w902588.w526801

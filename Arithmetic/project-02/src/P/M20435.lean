import P.M92955
import P.M03498

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem w248404 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hC : w325526) (hA : w900823)
    (ht : v696127 L t) : Nonempty (w267866 L t) := by
  obtain ⟨_, π, hπ, -⟩ := (hA.mean L Ω t ht).w683356 v752461.v906890
  obtain ⟨P⟩ := (hC.w807625 L (v752461.v906890 (L := L) (t := t)).1).nonempty
  exact ⟨(hπ P).choose⟩

theorem v983619 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hA : w900823) (ht : v696127 L t)
    (T : Finset Ω) : ∃ θ : w267866 L t → ℝ≥0, (∀ b, 1 ≤ θ b) ∧ v114827 (fun b => w553964 (θ b)) ∧ ∀ b, ∀ a ∈ T, b.1 a ≤ θ b := by
  have hM := hA.mean L Ω t ht
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => le_rfl, by simp only [w094607]; exact w702783, by simp⟩
  | insert a T _ ih =>
    obtain ⟨θ, h1, h2, h3⟩ := ih
    by_cases ha : a = 0
    · exact ⟨θ, h1, h2, by simpa [ha] using h3⟩
    refine ⟨fun b => max (θ b) (b.1 a), fun b => le_max_of_le_left (h1 b), ?_, fun b c hc => ?_⟩
    · convert hM.map₂ min _ _ (by simp) h2 (hM.product a ha).1 using 2 with b
      have p1 : 0 < θ b := one_pos.trans_le (h1 b)
      have p2 : 0 < b.1 a := zero_lt_iff.mpr (by simpa using ha)
      beta_reduce
      rcases le_total (θ b) (b.1 a) with h | h
      · rw [max_eq_right h, min_eq_right (w599189 p1 h)]
      · rw [max_eq_left h, min_eq_left (w599189 p2 h)]
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · exact le_max_right _ _
      · exact le_max_of_le_left (h3 b c hc)

theorem w476502 : w867497 := by
  intro ⟨hC, hA⟩ w667505 w960514 w399071 w178182 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL S₀ S a Z hW w469651
  have := hx.closed
  have hD := w178182 L Ω K t x ht hx B hB F y hy E l hL
  obtain ⟨hS, hmul, -⟩ := w399071 Ω F
  obtain ⟨n0, n1, w217862, hpos, hw⟩ := hW
  obtain ⟨w123069, u1, -, w991243, -⟩ := w960514 Ω F (w269440 Ω S₀) Z
  have u4 := w991243 (by rw [w469651.card hC]; exact hw)
  have hex : ∀ P : Z, ∃ c : F → Ω, w123069 (∑ s ∈ S₀, c s • s) = Pi.single P 1 := fun P => by
    obtain ⟨e, he, h⟩ : Pi.single P 1 ∈ (w169090 Ω (w269440 Ω S₀)).map w123069 := by rw [u4]; trivial
    rw [← w217862] at he
    obtain ⟨c, -, rfl⟩ := Submodule.mem_span_finset.mp he
    exact ⟨c, h⟩
  choose c hc using hex
  obtain ⟨θ, t1, t2, w823203⟩ := v983619 hA ht (Finset.univ.biUnion fun P : Z => S₀.image (c P))
  refine ⟨-(Z.card * v463997 fun b => w553964 (θ b)), fun R N N' nR hP s1 s2 ν ν' U U' hI hr hI' hm hH => ?_⟩
  have e1 := (hL.add _ _ _ hP.1 (w673287 n1) s1).1
  have e2 := (hL.add _ _ _ (w673287 n0) (w673287 nR) s2).1
  rw [(hL.cl S n1).1] at e1
  rw [(hL.cl S₀ n0).1, (hL.cl R nR).1] at e2
  have w233177 := (hP.1.add (w673287 n1)).congr s1
  have hP' : v010796 L t y B N' := ⟨w233177, hP.2.trans (by
    rw [hL.deg _ w233177, hL.deg _ hP.1, e1, v211053.w763942]; exact_mod_cast by omega)⟩
  have := hC.w581873 Ω F (E N)
  have w094317 : U = w169090 Ω (E N) :=
    Submodule.eq_of_le_of_finrank_eq ((hD _ hP).2 ν U hI).1 (by exact_mod_cast hr.trans (hD _ hP).1.symm)
  have w013148 := ((hD _ hP').2 ν' U' hI').1
  obtain ⟨ev, w247127, w187560, -, -⟩ := w960514 Ω F (E N') Z
  have w980156 : ∀ P : Z, v074912 (l (v510590 K R) P) := fun P => hL.size _ (w673287 nR) P
  have key : ∀ (b : w267866 L t) (z : Z → Ω), ∃ φ ∈ U', ev φ = z ∧ ν' b φ ≤ θ b * v930599 (fun P : Z => l (v510590 K R) P) b z := by
    intro b z
    have hr : ∀ P : Z, ∃ r ∈ R, b.1 (P.1.val (r * P.1.v901826 ^ w269440 Ω R P)) = l (v510590 K R) P b := fun P => by
      obtain ⟨r, -, h⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset R) ⟨⟨_, nR.choose_spec.1⟩, Finset.mem_univ _⟩
        fun i => b.1 (P.1.val (i / P.1.v901826 ^ low (fun s : R => (s : F)) P.1))
      exact ⟨r, r.2, by rw [(hL.cl R nR).2, v807956, h, ((hS R nR).2.2 P).1, zpow_neg, div_eq_mul_inv]⟩
    choose r r1 r2 using hr
    have w080042 : ∀ P : Z, P.1.val (r P * P.1.v901826 ^ w269440 Ω R P) ≠ 0 := fun P h => by
      have := (w980156 P).v585129 b
      rw [← r2, h, map_zero] at this
      exact lt_irrefl _ this
    have w502884 := hI'.1.1 b
    have m : ∀ P : Z, (∑ s ∈ S₀, c P s • s) * r P ∈ U' ∧ ν' b ((∑ s ∈ S₀, c P s • s) * r P) ≤ θ b := fun P => by
      have q : ∀ s ∈ S₀, c P s • s * r P ∈ U' ∧ ν' b (c P s • s * r P) ≤ θ b := fun s hs => by
        obtain ⟨w087246, w105579⟩ := hH _ (Finset.mem_coe.mpr (Finset.mul_mem_mul hs (r1 P)))
        rw [smul_mul_assoc, w586524 w502884 _ w087246]
        exact ⟨U'.smul_mem _ w087246, (mul_le_of_le_one_right' (w105579 b)).trans (w823203 b _ (Finset.mem_biUnion.mpr
          ⟨P, Finset.mem_univ _, Finset.mem_image_of_mem _ hs⟩))⟩
      rw [Finset.sum_mul]
      exact ⟨sum_mem fun s hs => (q s hs).1, w437064 w502884 _ q⟩
    refine ⟨∑ P : Z, (z P / P.1.val (r P * P.1.v901826 ^ w269440 Ω R P)) • ((∑ s ∈ S₀, c P s • s) * r P),
      sum_mem fun P _ => U'.smul_mem _ (m P).1, ?_, w437064 w502884 _ fun P _ => ⟨U'.smul_mem _ (m P).1, ?_⟩⟩
    · ext Q
      have q : ∀ P : Z, ev ((∑ s ∈ S₀, c P s • s) * r P) Q =
          (Pi.single P 1 : Z → Ω) Q * Q.1.val (r P * Q.1.v901826 ^ w269440 Ω R Q) := fun P => by
        have m0 : ∑ s ∈ S₀, c P s • s ∈ w169090 Ω (w269440 Ω S₀) := sum_mem fun s hs => Submodule.smul_mem _ _ ((hS S₀ n0).1 s hs)
        rw [w247127 _ (w013148 (m P).1), e2, w218599 hC m0 ((hS R nR).1 _ (r1 P)), ← u1 _ m0, hc]
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single Q]
      · rw [map_smul, Pi.smul_apply, q, Pi.single_eq_same, one_mul, smul_eq_mul, div_mul_cancel₀ _ (w080042 Q)]
      · intro P _ h
        rw [map_smul, Pi.smul_apply, q, Pi.single_eq_of_ne' h, zero_mul, smul_zero]
      · simp
    · rw [w586524 w502884 _ (m P).1, map_div₀, r2, mul_comm]
      exact mul_le_mul' (m P).2 (Finset.le_sup (f := fun P : Z => b.1 (z P) / l (v510590 K R) P b) (Finset.mem_univ P))
  obtain ⟨b₀⟩ := w248404 hC hA ht
  have w069986 : U'.map ev = ⊤ := eq_top_iff.mpr fun z _ => let ⟨φ, h, e, _⟩ := key b₀ z; ⟨φ, h, e⟩
  have w568829 : w169090 Ω (E N') ⊓ LinearMap.ker ev = U.map (LinearMap.mulLeft Ω a) := by
    have : E N' - ∑ P ∈ Z, Finsupp.single P 1 = E N - v964276 Ω a := by rw [e1, ← w469651.2.2]; abel
    rw [w187560, this, w094317]
    ext φ
    refine ⟨fun h => ⟨a⁻¹ * φ, (hmul a _ w469651.1 _).mp ?_, mul_inv_cancel_left₀ w469651.1 φ⟩, ?_⟩
    · rwa [mul_inv_cancel_left₀ w469651.1]
    · rintro ⟨ψ, h, rfl⟩
      exact (hmul a _ w469651.1 _).mpr h
  have w144442 : U' = w169090 Ω (E N') := le_antisymm w013148 fun ψ hψ => by
    obtain ⟨φ, h, e, -⟩ := key b₀ (ev ψ)
    have : ψ - φ ∈ w169090 Ω (E N') ⊓ LinearMap.ker ev := ⟨sub_mem hψ (w013148 h), by simp [e]⟩
    rw [w568829] at this
    obtain ⟨χ, h1, h2⟩ := this
    have := add_mem (hm χ h1).1 h
    rwa [show a * χ = ψ - φ from h2, sub_add_cancel] at this
  refine ⟨by rw [w144442]; exact (hD _ hP').1, ?_⟩
  rw [← w144442] at w568829
  obtain ⟨w087246, w105579⟩ := (hA.degree L Ω t ht F (Z → Ω) F).w720259 ν' ev U' hI'.1
  obtain ⟨g1, g2⟩ := w667505 L Ω t ht Z _ w980156
  rw [w069986] at w087246 w105579
  have w456038 := (hA.degree L Ω t ht (Z → Ω) (Z → Ω) F).map_le _ (fun b => v687809 (ν' b) ev U') LinearMap.id ⊤ θ g1
    (by rw [Submodule.map_id]; exact w087246) (fun b => one_pos.trans_le (t1 b)) t2 fun b z _ => by
      obtain ⟨φ, h, rfl, e⟩ := key b z
      exact (w287042 ev h).trans e
  rw [LinearMap.ker_id, inf_bot_eq, w390442 hA ht, Submodule.map_id, w105579, g2, w568829, finrank_top, finrank_fintype_fun_eq_card,
    Fintype.card_coe, Finset.sum_coe_sort Z fun P => v463997 fun b => w553964 (l (v510590 K R) P b)] at w456038
  have w475049 := w296584 hA ht (ν' := ν') (LinearMap.mulLeft Ω a) hI.1 (w034456 hA ht hI'.1 (w568829 ▸ inf_le_left))
    (fun b v w573381 => (hm v w573381).2 b) fun v _ h => (mul_eq_zero.mp h).resolve_left w469651.1
  linarith

end w439130.w893729.w657597

import P.M06377
import P.M66836

section

noncomputable section
namespace w403962.w820376.w057328
open w439130 w439130.V MvPolynomial NumberField _root_.w351061 w439130.V.w618655
  w820376.w233111 w820376.w233111.w596211
open Fintype (card)

theorem w280184 (w630204 : w233111.w732440) (relation : w233111.w424204)
    (model : w233111.w238437) :
    w454173 := by
  intro hlift w559697 hcover a G G' w424931 hquot w468319 hgen hinv g s F γ ι Ψ _ _ _ _ _ c e ρ num den x
      hs hι w703818 hρ
    het hx0 hnd
  obtain ⟨w350180, w004267⟩ := w424931
  obtain ⟨K, _, _, x', z, hloc, hF, hx, w844652, hind⟩ := w630204 hlift F γ ι s c e ρ x het
  have w744703 := w233111.w596211.w272356 _ c ρ x' w844652
  obtain ⟨γ', _, c', j, θ, W, B, A, w052936, hθ, hW, hB, hA, w295639, w220781⟩ :=
    hgen g s F K γ ι c e ρ x' hι (by omega) hρ w744703 hind
  dsimp only at w220781
  obtain ⟨w074644, w159613, w252659, hBA⟩ := w220781
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hx l).1
  have hvx : z.val ∘ x' = x := funext fun l => (hx l).2
  have w898788 : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  have hspec : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, w002467 (algebraMap F K ∘ c) x' P ∈ z.A ∧
      z.val (w002467 (algebraMap F K ∘ c) x' P) = w002467 c x P := by
    intro P
    have h := w233111.w596211.w901184 z hF c x' hxA P
    rwa [hvx] at h
  have w994600 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ,
      w002467 (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) =
          w002467 (algebraMap F K ∘ c) x' P := by
    intro P
    rw [w233111.w596211.w508652, Function.comp_assoc, w052936.1]
  have w713276 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, w002467 c x P ≠ 0 →
      w002467 (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) ≠ 0 := by
    intro P hP h0
    rw [w994600] at h0
    apply hP
    rw [← (hspec P).2, h0, w233111.w596211.v767216]
  have w235660 : ∀ l, x' l ≠ 0 :=
      fun l h0 => hx0 l (by rw [← (hx l).2, h0, w233111.w596211.v767216])
  set g₁ := G g + a + g with hg₁
  have w048693 := w233111.w596211.v190449 w350180 g
  have w567135 : g₁ ≤ G^[2] g := by
    have h := w233111.w596211.w254429 w350180 (G g)
    have h2 : 2 ≤ a + G g + 2 := by omega
    have h3 : 2 * (a + G g + 2) ≤ (a + G g + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul_right _ (le_trans h2 (Nat.le_mul_of_pos_right _ (by omega)))
    rw [show G^[2] g = G (G g) from rfl]
    omega
  have hcard : card γ' + card ι + card Ψ ≤ g₁ := by
    have := w052936.2.1
    omega
  obtain ⟨Φ, _, 𝓜, w806244, co, sym, w826531, -, w167635, w492443, huniv⟩ :=
      model w559697 hcover a G w350180 hinv g₁ s F K γ' ι Ψ
    c' e x' θ W B A (fun f => rename (Sum.map j id) (num f))
        (fun f => rename (Sum.map j id) (den f)) hs hcard
    (w408800.v483322.w450958.w586498
        (by omega) hθ) (w233111.w596211.w069882 (by omega) hW)
            (w233111.w596211.w069882 (by omega) hB)
    (fun l => w233111.w596211.w069882 (by omega) (hA l)) w295639 hind w235660
    (fun f => ⟨w408800.v483322.w450958.w586498 (by omega)
        (w408800.v483322.w450958.w903527 (hnd f).1 _),
      w408800.v483322.w450958.w586498
          (by omega) (w408800.v483322.w450958.w903527 (hnd f).2.1 _),
              w713276 _ (hnd f).2.2.1,
          w713276 _ (hnd f).2.2.2⟩)
    w074644 w159613 w252659 hBA
  set N := G^[4] g₁ with hN
  have w579747 : N ≤ G^[6] g := by
    rw [hN, show G^[6] g = G^[4] (G^[2] g) from (Function.iterate_add_apply G 4 2 g)]
    exact w233111.w596211.w496146 w350180 le_rfl w567135
  have w571671 : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi =>
      (w233111.w596211.w496146 w350180 hi le_rfl).trans (w004267 g)
  have w495959 : G g ≤ N := by
    have h := w233111.w596211.w496146 w350180 (i := 1) (j := 4)
        (by norm_num) (show g ≤ g₁ by omega)
    rw [Function.iterate_one] at h
    exact h
  have w616420 : G (G^[6] g) ≤ G' g := by
    rw [← Function.iterate_succ_apply' G 6 g]
    exact w571671 7 (by omega)
  have hS : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg
      fun k _ => w233111.w596211.w467624 (c k)
  have hC : ∑ k, ht (c' k) ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) := by
    calc ∑ k, ht (c' k) ≤ ∑ _k : γ', (G g : ℝ) * (1 + ∑ k, ht (c k)) :=
          Finset.sum_le_sum fun k _ => w052936.2.2 k
      _ = card γ' * ((G g : ℝ) * (1 + ∑ k, ht (c k))) := by simp [Finset.card_univ]
      _ ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast w052936.2.1) (by positivity)
  by_cases w785565 : w002467 c' (x ∘ e) 𝓜.dl = 0
  · left
    have hsub : w408800.v126221.subst c' 𝓜.dl ≠ 0 := by
      intro h0
      apply w167635.1.ne_zero
      rw [← w233111.w596211.w164211, h0, map_zero]
    have w307406 : aeval (x ∘ e) (w408800.v126221.subst c' 𝓜.dl) = 0 := by
      rw [w233111.w596211.w785495]
      exact w785565
    have hrel := relation N s F γ' c' 𝓜.dl (x ∘ e) w826531.2.2.2.1 hsub w307406
    have hM : (N + 1) * (1 + G g * G g) ≤ G' g :=
      (w233111.w596211.w542981 w350180 (by omega) (w495959.trans w579747)).trans w616420
    refine w233111.w596211.w652693 hrel (w579747.trans (w571671 6 (by omega))) ?_
    have := w233111.w596211.w788308 (Y := 0) hS le_rfl hC hM
    simpa using this
  have w175063 : G g ≤ G' g := by
    have h := w571671 1 (by omega)
    rwa [Function.iterate_one] at h
  by_cases w117968 : ∃ h : MvPolynomial (γ ⊕ ι) ℤ, v992012 g h ∧ w002467 c x h = 0 ∧
      w002467 (algebraMap F K ∘ c) x' h ≠ 0
  · left
    obtain ⟨h, hh, w767044, hh'⟩ := w117968
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨P, hP, hP0, w614946⟩ := w468319 g F K γ ι c (Finset.univ.map e) ρ h x'
        (by omega) hρ hh w744703
    rw [w233111.w596211.w164211 c x' h] at w614946
    have hrel := w233111.w596211.w656359 relation z hF e c P hP hP0 x' x hx
        (hspec h).1 hh'
      (by rw [(hspec h).2, w767044]) w614946
    have h2 : G g + 1 ≤ G' g := le_trans
        (show G g + 1 ≤ G (G g) by have := w233111.w596211.v190449 w350180 (G g); omega)
      (w571671 2 (by omega))
    refine w233111.w596211.w652693 hrel w175063 (mul_le_mul_of_nonneg_right
        (by exact_mod_cast h2)
        (by positivity))
  · right
    push Not at w117968
    obtain ⟨w971667, w729648⟩ := w233111.w596211.w901184 z hF c' (x' ∘ e)
        (fun i => hxA _) 𝓜.dl
    rw [w898788] at w729648
    obtain ⟨w254123, w189219⟩ := w233111.w596211.w901184 z hF c' x' hxA θ
    rw [hvx] at w189219
    have w173606 : ∀ f, w806244 f ∈ z.A ∧
        w002467 c' (x ∘ e) 𝓜.dl * z.val (w806244 f) = w678977 c' (x ∘ e)
            (w002467 c' x θ) (𝓜.el f) := by
      intro f
      obtain ⟨w558622, w606282⟩ := w233111.w596211.w713799 z hF c' (x' ∘ e)
          (fun i => hxA _) w254123 (𝓜.el f)
      rw [w898788, w189219] at w606282
      have hinv : (w002467 (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ ∈ z.A :=
        hloc _ w971667 (by rw [w729648]; exact w785565)
      have hmem : w806244 f ∈ z.A := by
        have h := w167635.2.2 f
        have hq : w806244 f = (w002467 (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ *
            w678977 (algebraMap F K ∘ c') (x' ∘ e) (w002467 (algebraMap F K ∘ c')
                x' θ)
                (𝓜.el f) := by
          rw [← h, inv_mul_cancel_left₀ w167635.1.ne_zero]
        rw [hq]
        exact z.A.mul_mem hinv w558622
      refine ⟨hmem, ?_⟩
      rw [← w729648, ← w233111.w596211.v939105 z w971667 hmem, w167635.2.2 f, w606282]
    have hWx : w678977 c' (x ∘ e) (w002467 c' x θ) 𝓜.W = 0 := by
      obtain ⟨-, w529228⟩ := w233111.w596211.w713799 z hF c' (x' ∘ e)
          (fun i => hxA _) w254123 𝓜.W
      rw [w898788, w189219, w167635.2.1, w233111.w596211.v767216] at w529228
      exact w529228.symm
    refine ⟨γ', Φ, inferInstance, inferInstance, 𝓜, c', j, w002467 c' x θ,
        fun f => z.val (w806244 f),
      co, sym, ⟨w052936.1, w052936.2.1.trans w175063, fun k => (w052936.2.2 k).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast w175063) (by positivity))⟩,
      w233111.w596211.w686104 (w579747.trans (w571671 6 (by omega))) w826531,
          ⟨isUnit_iff_ne_zero.mpr w785565, hWx, fun f => (w173606 f).2⟩,
      ?_, ?_, ?_⟩
    · funext l
      simp only [Function.comp_apply]
      rw [show w806244 (co l) = x' l from congrFun w492443 l, (hx l).2]
    · intro f
      have hq := w233111.w596211.w259886 c' x e θ (𝓜.el f) 𝓜.dl
          (w408800.v483322.w450958.w586498 w495959 hθ)
          (w826531.2.2.2.2.2.1 f)
        w826531.2.2.2.1 w785565 (w173606 f).2
      have w774704 := hquot ((N + 1) ^ 2) F (γ' ⊕ ι) (Sum.elim c' x) _ hq
      rw [Fintype.sum_sum_type] at w774704
      simp only [Sum.elim_inl, Sum.elim_inr] at w774704
      have hsq : (N + 1) ^ 2 ≤ G N := by
        refine le_trans ?_ (w233111.w596211.w254429 w350180 N)
        calc (N + 1) ^ 2 ≤ (a + N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (a + N + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hY : G ((N + 1) ^ 2) ≤ G^[8] g := by
        have h := w233111.w596211.w496146 w350180 (i := 2) (j := 2) le_rfl w579747
        rw [← Function.iterate_add_apply] at h
        exact le_trans (w350180.1 hsq) h
      have w093538 : G g ≤ G^[8] g := by
        have h := w233111.w596211.w496146 w350180 (i := 1) (j := 8)
            (by norm_num) (le_refl g)
        rwa [Function.iterate_one] at h
      have w756733 : G (G^[8] g) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G 8 g]
        exact w004267 g
      have hM : G ((N + 1) ^ 2) * (1 + G g * G g) ≤ G' g :=
        (w233111.w596211.w542981 w350180 (by omega) w093538).trans w756733
      have hX : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg
          fun l _ => w233111.w596211.w467624 _
      rw [← add_assoc] at w774704
      exact w774704.trans (w233111.w596211.w788308 hS hX hC hM)
    · intro S _ c'' T Θ v' w577065 w575759
      obtain ⟨h1, h2, h3⟩ := huniv S c'' T Θ v' w577065 w575759
      refine ⟨h1, fun f => ?_, fun h hh w767044 => ?_⟩
      · simpa only [w233111.w596211.w508652] using h2 f
      · have h4 := h3 (rename (Sum.map j id) h) (by rw [w994600]; exact w117968 h hh w767044)
        rwa [w233111.w596211.w508652] at h4

end w403962.w820376.w057328

module

public import Q.M64183

@[expose] public section

open Finset w552359 v921748

namespace w357961.v651840

set_option linter.unusedSectionVars false

variable {K V J : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype J]
  [DecidableEq J]

structure v798222 (φ : w662671 K V → ℝ) (𝒲 : Set (w662671 K (V ⊕ J) × ℝ)) : Prop where
  one : (1, 1) ∈ 𝒲
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, (w.1 * w'.1, w.2 * w'.2) ∈ 𝒲
  pos : ∀ w ∈ 𝒲, 0 < w.2
  le : ∀ w ∈ 𝒲, ∀ f, φ (w482155 (w391106 f w.1.f)) ≤ w.2

noncomputable def lift (φ : w662671 K V → ℝ) (𝒲 : Set (w662671 K (V ⊕ J) × ℝ)) (U : w662671 K (V ⊕ J)) : ℝ :=
  sSup {r | ∃ w ∈ 𝒲, ∃ f, r = φ (w482155 (w391106 f (w595371 U.f w.1.f))) / w.2}

variable {φ : w662671 K V → ℝ} {𝒲 : Set (w662671 K (V ⊕ J) × ℝ)}

private lemma w933276 (y : V ⊕ J → Unit) : (1 : w662671 K (V ⊕ J)).f y = 1 := rfl

private lemma w121695 (S T : w662671 K (V ⊕ J)) : (S * T).f = w595371 S.f T.f := rfl

theorem v798222.small (hw : v798222 φ 𝒲) (h : w467740 φ) (U : w662671 K (V ⊕ J)) (hU : U ≼ 1) {w}
    (hm : w ∈ 𝒲) (f) : φ (w482155 (w391106 f (w595371 U.f w.1.f))) ≤ w.2 :=
  let ⟨f', hf⟩ := w203323 ((hU.mul (v949032.v419109 w.1.f)).trans
    (v949032.sub' (fun _ z => z.2) fun x => one_mul _)) f
  (h.v163401 hf).trans (hw.le w hm f')

theorem v798222.v555435 (hw : v798222 φ 𝒲) (h : w467740 φ) (U : w662671 K (V ⊕ J)) {w} (hm : w ∈ 𝒲) (f) :
    φ (w482155 (w391106 f (w595371 U.f w.1.f))) ≤ lift φ 𝒲 U * w.2 :=
  (div_le_iff₀ (hw.pos w hm)).1 <| le_csSup ⟨_, by
    classical
    rintro _ ⟨w, hm, f, rfl⟩
    exact (div_le_iff₀ (hw.pos w hm)).2 <| h.v812981
      (fun y => w391106 f (w595371 (fun x => if x = y then U.f y else 0) w.1.f))
      (fun x => by simp only [w391106, w595371]; rw [sum_comm]; simp [ite_mul, mul_ite])
      fun y => hw.small h (w482155 fun x => if x = y then U.f y else 0)
        (w993582 U.f y (1 : w662671 K (V ⊕ J)).f (fun _ => ()) one_ne_zero) hm f⟩ ⟨w, hm, f, rfl⟩

private lemma v481252 (hw : v798222 φ 𝒲) (h : w467740 φ) {X : Type} [Fintype X] {S : (V ⊕ J → X) → K} (U) {w}
    (hm : w ∈ 𝒲) (hS : v949032 S (w595371 U.f w.1.f)) (f : J → X → K) : φ (w482155 (w391106 f S)) ≤ lift φ 𝒲 U * w.2 :=
  let ⟨f', hf⟩ := w203323 hS f; (h.v163401 hf).trans (hw.v555435 h U hm f')

theorem v798222.v391976 (hw : v798222 φ 𝒲) (U : w662671 K (V ⊕ J)) {b : ℝ}
    (H : ∀ w ∈ 𝒲, ∀ f, φ (w482155 (w391106 f (w595371 U.f w.1.f))) ≤ b * w.2) : lift φ 𝒲 U ≤ b :=
  csSup_le ⟨_, (1, 1), hw.one, 0, rfl⟩ <| by
    rintro _ ⟨w, hm, f, rfl⟩; exact (div_le_iff₀ (hw.pos w hm)).2 (H w hm f)

theorem v798222.v386819 (hw : v798222 φ 𝒲) (h : w467740 φ) : v100803 (lift φ 𝒲) :=
  ⟨fun S T hST => hw.v391976 S fun w hm => v481252 hw h T hm (hST.mul (v949032.v419109 _)),
    fun X _ F G => hw.v391976 _ fun w hm f => ((h.v163401 (v949032.sub' (fun _ x => x) fun x => by
      simp [w391106, w595371, add_mul, mul_add, sum_add_distrib])).trans ((h.add ..).trans
      (add_le_add (hw.v555435 h (w482155 F) hm f) (hw.v555435 h (w482155 G) hm f)))).trans_eq
      (add_mul ..).symm,
    fun X _ => le_antisymm (hw.v391976 _ fun w hm f => by
      simp [show w391106 f (w595371 0 w.1.f) = 0 from funext fun _ => by simp [w391106, w595371], h.zero])
      (by simpa using (h.tov100803.v479103 _).trans
            (hw.v555435 h (w482155 (0 : (V ⊕ J → X) → K)) hw.one 0))⟩

theorem v798222.v653947 (hw : v798222 φ 𝒲) (h : w467740 φ) : lift φ 𝒲 1 = 1 := by
  refine le_antisymm (hw.v391976 1 fun w hm f => (hw.small h 1 (v949032.v419109 _) hm f).trans_eq
    (one_mul _).symm) ?_
  simpa using (h.v207317 _ (fun _ => ((), ())) (by
    simp [w391106, w595371, w933276, show Fintype.card (1 : w662671 K (V ⊕ J)).X = 1 from rfl])).trans
    (hw.v555435 h 1 hw.one fun _ _ => 1)

theorem v798222.w215645 (hw : v798222 φ 𝒲) (h : w467740 φ) {w} (hm : w ∈ 𝒲) (U : w662671 K (V ⊕ J)) :
    lift φ 𝒲 (w.1 * U) ≤ w.2 * lift φ 𝒲 (1 * U) :=
  hw.v391976 _ fun w' hm' f => (v481252 hw h (1 * U) (hw.mul w hm w' hm')
    (v949032.sub' (fun _ z => (((), z.1.2), z.1.1, z.2)) fun x => by simp only [w595371, w121695, w933276]; ring)
    f).trans_eq (by dsimp only; ring)

theorem v798222.w487879 (hw : v798222 φ 𝒲) (h : w467740 φ) (T : w662671 K V) (U : w662671 K (V ⊕ J)) :
    lift φ 𝒲 (w482155 (w384715 J T.f) * U) ≤ φ T * lift φ 𝒲 (1 * U) :=
  hw.v391976 _ fun w hm f => by
    obtain ⟨f', hf⟩ := w203323 (S := w595371 (w482155 (w384715 J T.f) * U).f w.1.f)
      (T := w595371 (w384715 J T.f) (w595371 (1 * U).f w.1.f))
      (v949032.sub' (fun _ z => (z.1.1, ((), z.1.2), z.2)) fun x => by
        simp only [w595371, w121695, w933276, w384715]; ring) f
    rw [w789233] at hf
    exact (h.v163401 hf).trans_eq (h.mul' ..) |>.trans
      ((mul_le_mul_of_nonneg_left (hw.v555435 h (1 * U) hm _)
      (h.tov100803.v479103 T)).trans_eq (mul_assoc ..).symm)

theorem v798222.w754883 (hw : v798222 φ 𝒲) (h : w467740 φ) (T : w662671 K V) (U : w662671 K (V ⊕ J)) :
    φ T * lift φ 𝒲 (1 * U) ≤ lift φ 𝒲 (w482155 (w384715 J T.f) * U) := by
  classical
  rcases (h.tov100803.v479103 T).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact (hw.v386819 h).v479103 _
  obtain ⟨t, -⟩ := Function.ne_iff.1 fun e : T.f = 0 =>
    h0.ne' (show φ (w482155 T.f) = 0 by rw [e]; exact h.zero _)
  rw [mul_comm, ← le_div_iff₀ h0]
  refine hw.v391976 _ fun w hm f => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' h0, ← h.mul' T.f]
  let F : J → T.X × _ → K := fun j s => if s.1 = t default then f j s.2 else 0
  rw [show w595371 T.f (w391106 f (w595371 (1 * U).f w.1.f)) = w391106 F (w595371 (w384715 J T.f) (w595371 (1 * U).f w.1.f)) by
    rw [w789233]; congr 2; ext j u; simp [F]]
  exact v481252 hw h _ hm (v949032.sub' (fun _ z => ((z.1, z.2.1.2), z.2.2)) fun x => by
    simp only [w595371, w121695, w933276, w384715]; ring) F

theorem v798222.w818397 (hw : v798222 φ 𝒲) (h : w467740 φ) : ∃ φ' : w662671 K (V ⊕ J) → ℝ, w467740 φ' ∧
    (∀ w ∈ 𝒲, φ' w.1 ≤ w.2) ∧ ∀ T : w662671 K V, φ' (w482155 (w384715 J T.f)) = φ T := by
  obtain ⟨φ', h', hR⟩ := (hw.v386819 h).v657442 (hw.v653947 h)
    ((Set.range fun w : 𝒲 => (1, w.1.1, w.1.2, 1)) ∪
      Set.range (fun T => (φ T, 1, 1, w482155 (w384715 J T.f))) ∪
      Set.range fun T => (1, w482155 (w384715 J T.f), φ T, 1)) (by
      rintro _ ((⟨⟨w, hm⟩, rfl⟩ | ⟨T, rfl⟩) | ⟨T, rfl⟩) U
      · simpa using hw.w215645 h hm U
      · simpa using hw.w754883 h T U
      · simpa using hw.w487879 h T U)
  exact ⟨φ', h', fun w hm => by simpa [h'.one] using hR _ (.inl (.inl ⟨⟨w, hm⟩, rfl⟩)), fun T =>
    le_antisymm (by simpa [h'.one] using hR _ (.inr ⟨T, rfl⟩))
      (by simpa [h'.one] using hR _ (.inl (.inr ⟨T, rfl⟩)))⟩

theorem w578851 {X : Type} [Fintype X] (f : J → X → K) (W : (V ⊕ J → X) → K) :
    v949032 (w384715 J (w391106 f W)) W := by
  classical
  refine ⟨fun u x y => Sum.elim (fun _ => if y = x then 1 else 0) (fun j => f j y) u, fun z => ?_⟩
  rw [← (Equiv.sumArrowEquivProdArrow V J X).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_eq_single (fun v => z (.inl v))]
  · simp [Fintype.prod_sum_type, w384715, w391106]; rfl
  · intro a ha
    obtain ⟨v, w573381⟩ := Function.ne_iff.1 ha
    exact sum_eq_zero fun t _ => by
      rw [Fintype.prod_sum_type, prod_eq_zero (mem_univ v) (by simp [w573381]), zero_mul, zero_mul]

end w357961.v651840

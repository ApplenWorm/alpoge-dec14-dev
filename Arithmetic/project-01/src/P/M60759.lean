module

public import Q.M64183

@[expose] public section

open Finset w552359 v921748

namespace w357961.v651840

set_option linter.unusedSectionVars false

variable {K V J : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype J] [DecidableEq J]

structure v798222 (φ : w662671 K V → ℝ) (𝒲 : Set (w662671 K (V ⊕ J) × ℝ)) : Prop where
  one : (1, 1) ∈ 𝒲
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, (w.1 * w'.1, w.2 * w'.2) ∈ 𝒲
  pos : ∀ w ∈ 𝒲, 0 < w.2
  le : ∀ w ∈ 𝒲, ∀ f, φ (w482155 (w391106 f w.1.f)) ≤ w.2

noncomputable def lift (φ : w662671 K V → ℝ) (𝒲 : Set (w662671 K (V ⊕ J) × ℝ)) (U : w662671 K (V ⊕ J)) : ℝ :=
  sSup {r | ∃ w ∈ 𝒲, ∃ f, r = φ (w482155 (w391106 f (w595371 U.f w.1.f))) / w.2}

variable {φ : w662671 K V → ℝ} {𝒲 : Set (w662671 K (V ⊕ J) × ℝ)}

theorem v798222.small (hw : v798222 φ 𝒲) (h : w467740 φ) (U : w662671 K (V ⊕ J)) (hU : U ≼ 1) {w} (hm : w ∈ 𝒲) (f) :
    φ (w482155 (w391106 f (w595371 U.f w.1.f))) ≤ w.2 := by
  obtain ⟨f', hf⟩ := w203323 ((hU.mul (v949032.v419109 w.1.f)).trans (v949032.sub' (fun _ s => s.2) fun x => one_mul _)) f
  exact (h.v163401 hf).trans (hw.le w hm f')

theorem v798222.v555435 (hw : v798222 φ 𝒲) (h : w467740 φ) (U : w662671 K (V ⊕ J)) {w} (hm : w ∈ 𝒲) (f) :
    φ (w482155 (w391106 f (w595371 U.f w.1.f))) ≤ lift φ 𝒲 U * w.2 := by
  classical
  rw [← div_le_iff₀ (hw.pos w hm)]
  refine le_csSup ⟨Fintype.card (V ⊕ J → U.X), ?_⟩ ⟨w, hm, f, rfl⟩
  rintro _ ⟨w, hm, f, rfl⟩
  rw [div_le_iff₀ (hw.pos w hm)]
  refine h.v812981 (fun y => w391106 f (w595371 (fun x => if x = y then U.f y else 0) w.1.f)) (fun x => ?_)
    fun y => hw.small h (w482155 fun x => if x = y then U.f y else 0) ?_ hm f
  · simp only [w391106, w595371]
    rw [sum_comm]
    simp
  · convert w993582 U.f y (1 : w662671 K (V ⊕ J)).f (fun _ => ()) one_ne_zero

theorem v798222.v391976 (hw : v798222 φ 𝒲) (U : w662671 K (V ⊕ J)) {b : ℝ}
    (H : ∀ w ∈ 𝒲, ∀ f, φ (w482155 (w391106 f (w595371 U.f w.1.f))) ≤ b * w.2) : lift φ 𝒲 U ≤ b := by
  refine csSup_le ⟨_, _, hw.one, 0, rfl⟩ ?_
  rintro _ ⟨w, hm, f, rfl⟩
  rw [div_le_iff₀ (hw.pos w hm)]
  exact H w hm f

theorem v798222.v386819 (hw : v798222 φ 𝒲) (h : w467740 φ) : v100803 (lift φ 𝒲) where
  mono S T H := hw.v391976 _ fun w hm f => by
    obtain ⟨f', hf⟩ := w203323 (H.mul (v949032.v419109 w.1.f)) f
    exact (h.v163401 hf).trans (hw.v555435 h T hm f')
  add X _ F G := hw.v391976 _ fun w hm f => by
    have : w391106 f (w595371 (F + G) w.1.f) = w391106 f (w595371 F w.1.f) + w391106 f (w595371 G w.1.f) :=
      funext fun x => by simp [w391106, w595371, add_mul, mul_add, sum_add_distrib]
    refine le_trans (le_of_eq (congrArg (fun t => φ (w482155 t)) this)) ((h.add _ _ _).trans ?_)
    linarith [hw.v555435 h (w482155 F) hm f, hw.v555435 h (w482155 G) hm f]
  zero X _ := by
    refine le_antisymm (hw.v391976 _ fun w hm f => ?_) ?_
    · have : w391106 f (w595371 (0 : (V ⊕ J → X) → K) w.1.f) = 0 := funext fun x => by simp [w391106, w595371]
      exact le_trans (le_of_eq (congrArg (fun t => φ (w482155 t)) this)) (by simp [h.zero])
    · simpa using (h.v479103 _).trans (hw.v555435 h _ hw.one 0)

theorem v798222.v653947 (hw : v798222 φ 𝒲) (h : w467740 φ) : lift φ 𝒲 1 = 1 := by
  refine le_antisymm (hw.v391976 _ fun w hm f => by simpa using hw.small h 1 (v949032.v419109 _) hm f) ?_
  have := hw.v555435 h 1 hw.one fun _ _ => 1
  rw [mul_one] at this
  refine (h.v207317 _ (fun _ => ((), ())) ?_).trans this
  show (∑ t : J → Unit × Unit, (∏ j, 1 : K) * (1 * 1)) ≠ 0
  simp

theorem v798222.w215645 (hw : v798222 φ 𝒲) (h : w467740 φ) {w} (hm : w ∈ 𝒲) (U : w662671 K (V ⊕ J)) :
    lift φ 𝒲 (w.1 * U) ≤ w.2 * lift φ 𝒲 (1 * U) := by
  refine hw.v391976 _ fun w' hm' f => ?_
  obtain ⟨f', hf⟩ := w203323 (S := w595371 (w595371 w.1.f U.f) w'.1.f)
    (T := w595371 (w595371 (1 : w662671 K (V ⊕ J)).f U.f) (w595371 w.1.f w'.1.f))
    (v949032.sub' (fun _ s => (((), s.1.2), s.1.1, s.2)) fun x => by
      show _ * _ * _ = 1 * _ * (_ * _)
      ring) f
  refine (h.v163401 hf).trans ((hw.v555435 h (1 * U) (hw.mul w hm w' hm') f').trans (le_of_eq ?_))
  ring

theorem v798222.w487879 (hw : v798222 φ 𝒲) (h : w467740 φ) (T : w662671 K V) (U : w662671 K (V ⊕ J)) :
    lift φ 𝒲 (w482155 (w384715 J T.f) * U) ≤ φ T * lift φ 𝒲 (1 * U) := by
  refine hw.v391976 _ fun w hm f => ?_
  obtain ⟨f', hf⟩ := w203323 (T := w595371 (w384715 J T.f) (w595371 (1 * U).f w.1.f)) (S := w595371 (w595371 (w384715 J T.f) U.f) w.1.f)
    (v949032.sub' (fun _ s => (s.1.1, ((), s.1.2), s.2)) fun x => by
      show _ * _ * _ = _ * (1 * _ * _)
      rw [one_mul, mul_assoc]) f
  refine (h.v163401 hf).trans ?_
  rw [w789233, h.mul', mul_assoc]
  exact mul_le_mul_of_nonneg_left (hw.v555435 h _ hm _) (h.v479103 _)

theorem v798222.w754883 (hw : v798222 φ 𝒲) (h : w467740 φ) (T : w662671 K V) (U : w662671 K (V ⊕ J)) :
    φ T * lift φ 𝒲 (1 * U) ≤ lift φ 𝒲 (w482155 (w384715 J T.f) * U) := by
  classical
  rcases (h.v479103 T).eq_or_lt with h0 | h0
  · simpa [← h0] using (hw.v386819 h).v479103 _
  have hT : T.f ≠ 0 := fun e => by
    have : φ T = 0 := (congrArg (fun t => φ (w482155 t)) e).trans (h.zero _)
    exact h0.ne' this
  obtain ⟨t, -⟩ := Function.ne_iff.1 hT
  rw [← le_div_iff₀' h0]
  refine hw.v391976 _ fun w hm f => ?_
  obtain ⟨f', hf⟩ := w203323 (S := w595371 (w384715 J T.f) (w595371 (1 * U).f w.1.f)) (T := w595371 (w595371 (w384715 J T.f) U.f) w.1.f)
    (v949032.sub' (fun _ s => ((s.1, s.2.1.2), s.2.2)) fun x => by
      show _ * (1 * _ * _) = _ * _ * _
      rw [one_mul, mul_assoc]) fun j s => if s.1 = t default then f j s.2 else 0
  have := (h.v163401 hf).trans (hw.v555435 h (w482155 (w384715 J T.f) * U) hm f')
  rw [w789233, h.mul'] at this
  rw [div_mul_eq_mul_div, le_div_iff₀' h0]
  simpa using this

theorem v798222.w818397 (hw : v798222 φ 𝒲) (h : w467740 φ) : ∃ φ' : w662671 K (V ⊕ J) → ℝ, w467740 φ' ∧
    (∀ w ∈ 𝒲, φ' w.1 ≤ w.2) ∧ ∀ T : w662671 K V, φ' (w482155 (w384715 J T.f)) = φ T := by
  obtain ⟨φ', h', H⟩ := (hw.v386819 h).v657442 (hw.v653947 h)
    {r | (∃ w ∈ 𝒲, r = (1, w.1, w.2, 1)) ∨ ∃ T : w662671 K V, r = (φ T, 1, 1, w482155 (w384715 J T.f)) ∨
      r = (1, w482155 (w384715 J T.f), φ T, 1)} (by
      rintro _ (⟨w, hm, rfl⟩ | ⟨T, rfl | rfl⟩) U <;> rw [one_mul]
      exacts [hw.w215645 h hm U, hw.w754883 h T U, hw.w487879 h T U])
  refine ⟨φ', h', fun w hm => by simpa [h'.one] using H _ (.inl ⟨w, hm, rfl⟩), fun T => le_antisymm ?_ ?_⟩
  · simpa [h'.one] using H _ (.inr ⟨T, .inr rfl⟩)
  · simpa [h'.one] using H _ (.inr ⟨T, .inl rfl⟩)

theorem w578851 {X : Type} [Fintype X] (f : J → X → K) (W : (V ⊕ J → X) → K) : v949032 (w384715 J (w391106 f W)) W := by
  classical
  refine ⟨fun v a b => v.elim (fun _ => if b = a then 1 else 0) fun j => f j b, fun x => ?_⟩
  rw [← (Equiv.sumArrowEquivProdArrow V J X).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_eq_single fun v => x (.inl v)]
  · refine sum_congr rfl fun t _ => ?_
    rw [Fintype.prod_sum_type]
    show _ = (∏ v, if x (.inl v) = x (.inl v) then 1 else 0) * (∏ j, f j (t j)) *
      W (Sum.elim (fun v => x (.inl v)) t)
    simp
  · intro y hy
    obtain ⟨v, w573381⟩ := Function.ne_iff.1 hy
    refine sum_eq_zero fun t _ => ?_
    rw [prod_eq_zero (mem_univ (Sum.inl v)) (ite_eq_right w573381), zero_mul]

end w357961.v651840

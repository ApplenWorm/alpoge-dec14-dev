import Mathlib
import P.M76958
import P.M03660
import P.M36621
import P.M15430
import P.M63596
import P.M45261
import P.M43028
import P.M58798
import P.M91952
import P.M31530
import P.M77357

set_option autoImplicit false
noncomputable section
namespace w399838.U.v129527
open w581521 MvPolynomial Function

section
variable {D E : w581521.w063846} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n)

def w747853 (i : Fin j) (z : w295602 E.n ℝ) : w295602 D.n ℝ := fun a => z (e (i, a))

theorem w024163 (z : w295602 E.n ℝ) : w399838.U.w283160 e (fun i => w747853 e i z) = z := by
  funext k
  simp [w399838.U.w283160, w747853]

theorem w003188 (p : Fin j → w295602 D.n ℝ) (i : Fin j) : w747853 e i (w399838.U.w283160 e p) = p i := by
  funext a
  simp [w399838.U.w283160, w747853]

theorem w809505 (w857491 : w399838.U.w353565 e) (z : w295602 E.n ℝ) : z ∈ E.X ↔ ∀ i, w747853 e i z ∈ D.X := by
  conv_lhs => rw [← w024163 e z]
  exact w857491.2.1 _

theorem w842394 {κ : Type} (f : Fin j → κ → ℂ) (c d : Fin j → κ) (i : Fin j) :
    (∏ l, f l (c l)) * ∏ l, f l (d l) = (∏ l, f l (update c i (d i) l)) * ∏ l, f l (update d i (c i) l) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases h : l = i
  · subst h
    simp [mul_comm]
  · simp [update_of_ne h]

theorem w786290 (w857491 : w399838.U.w353565 e) {κ : Type} [Fintype κ] (θ : w295602 D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ))
    (m : w810138.F.v827334 D.X θ 𝒯) : ∃ w942810 : Finset (Finset (Fin j → κ)), w810138.F.v827334 E.X (w399838.U.v458770 e θ) w942810 := by
  classical
  refine ⟨(Fintype.piFinset fun _ : Fin j => 𝒯).image Fintype.piFinset, ?_, ?_, ?_⟩
  · intro z hz h0
    have h := (w809505 e w857491 z).1 hz
    have hc : ∀ i, ∃ t, θ (w747853 e i z) t ≠ 0 := fun i => Function.ne_iff.1 (m.ne _ (h i))
    choose c hc using hc
    have h1 : (∏ i, θ (w747853 e i z) (c i)) = 0 := congrFun h0 c
    exact Finset.prod_ne_zero_iff.2 (fun i _ => hc i) h1
  · intro z hz
    have h := (w809505 e w857491 z).1 hz
    choose T hT hT' using fun i => m.w344779 _ (h i)
    refine ⟨Fintype.piFinset T, Finset.mem_image.2 ⟨T, Fintype.mem_piFinset.2 hT, rfl⟩, ?_⟩
    refine Finset.prod_ne_zero_iff.2 fun c hc => ?_
    show (∏ i, θ (w747853 e i z) (c i)) ≠ 0
    exact Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.1 (hT' i) _ (Fintype.mem_piFinset.1 hc i)
  · rintro x hx0 ⟨T', w236145, w918644⟩ hrel
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 w236145
    have hT := Fintype.mem_piFinset.1 hT
    obtain ⟨c0, hc0, w613870⟩ : ∃ c0 : Fin j → κ, x c0 ≠ 0 ∧
        ∀ i, ∃ S ∈ 𝒯, ∏ t ∈ S, x (update c0 i t) ≠ 0 := by
      by_cases hE : ∃ l, T l = ∅
      · obtain ⟨l, hl⟩ := hE
        obtain ⟨c0, hc0⟩ := Function.ne_iff.1 hx0
        have hemp : (∅ : Finset κ) ∈ 𝒯 := by
          rw [← hl]
          exact hT l
        exact ⟨c0, hc0, fun _ => ⟨∅, hemp, by simp⟩⟩
      · push_neg at hE
        have w713276 : ∀ l, (T l).Nonempty := fun l => by simpa [Finset.nonempty_iff_ne_empty] using hE l
        have hmem : ∀ c ∈ Fintype.piFinset T, x c ≠ 0 := fun c hc => Finset.prod_ne_zero_iff.1 w918644 c hc
        refine ⟨fun l => (w713276 l).choose, hmem _ (Fintype.mem_piFinset.2 fun l => (w713276 l).choose_spec),
          fun i => ⟨T i, hT i, Finset.prod_ne_zero_iff.2 fun t ht => hmem _ (Fintype.mem_piFinset.2 fun l => ?_)⟩⟩
        by_cases h : l = i
        · subst h
          simpa using ht
        · rw [update_of_ne h]
          exact (w713276 l).choose_spec
    have w228768 : ∀ c d : Fin j → κ, ∀ i, x c * x d = x (update c i (d i)) * x (update d i (c i)) := by
      intro c d i
      have h := hrel (1 + 1) (X c * X d - X (update c i (d i)) * X (update d i (c i)))
        (((isHomogeneous_X ℂ c).mul (isHomogeneous_X ℂ d)).sub
          ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))) (fun τ _ => by
          simp only [eval_sub, eval_mul, eval_X]
          exact sub_eq_zero.2 (w842394 (fun l => θ (w747853 e l τ)) c d i))
      simp only [eval_sub, eval_mul, eval_X] at h
      exact sub_eq_zero.1 h
    have dec : ∀ c : Fin j → κ, ∀ s : Finset (Fin j), x c * x c0 ^ s.card =
        x (fun l => if l ∈ s then c0 l else c l) * ∏ i ∈ s, x (update c0 i (c i)) := by
      intro c s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.card_insert_of_notMem hi, pow_succ, ← mul_assoc, ih, Finset.prod_insert hi]
        have h := w228768 (fun l => if l ∈ s then c0 l else c l) c0 i
        have h1 : update (fun l => if l ∈ s then c0 l else c l) i (c0 i) =
            fun l => if l ∈ insert i s then c0 l else c l := by
          funext l
          by_cases hl : l = i
          · subst hl
            simp
          · simp [update_of_ne hl, Finset.mem_insert, hl]
        rw [h1] at h
        simp only [hi, ↓reduceIte] at h
        linear_combination (∏ i ∈ s, x (update c0 i (c i))) * h
    have w160512 : ∀ i (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ τ ∈ D.X, eval (θ τ) P = 0) →
        eval (fun t => x (update c0 i t)) P = 0 := by
      intro i k P hP hV
      have h := hrel k (rename (fun t => update c0 i t) P) hP.rename_isHomogeneous (fun τ hτ => by
        have hs := (w809505 e w857491 τ).1 hτ
        rw [eval_rename]
        have h3 : (w399838.U.v458770 e θ τ ∘ fun t => update c0 i t) =
            fun t => (∏ l ∈ Finset.univ.erase i, θ (w747853 e l τ) (c0 l)) * θ (w747853 e i τ) t := by
          funext t
          show (∏ l, θ (w747853 e l τ) (update c0 i t l)) = _
          rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self,
            Finset.prod_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)]]
        rw [h3, w299695.U.w802107.v563462 hP, hV _ (hs i), mul_zero])
      rw [eval_rename] at h
      exact h
    have w915231 : ∀ i, (fun t => x (update c0 i t)) ≠ 0 := fun i h => hc0 (by
      have := congrFun h (c0 i)
      simpa using this)
    choose τ hτ w484628 using fun i => m.image _ (w915231 i) (w613870 i) (w160512 i)
    choose s hs0 hs using fun i => show ∃ s : ℂ, s ≠ 0 ∧ (fun t => x (update c0 i t)) = s • θ (τ i) from w484628 i
    refine ⟨w399838.U.w283160 e τ, (w857491.2.1 τ).2 hτ, ?_⟩
    show ∃ s : ℂ, s ≠ 0 ∧ x = s • w399838.U.v458770 e θ (w399838.U.w283160 e τ)
    refine ⟨x c0 * (x c0 ^ j)⁻¹ * ∏ i, s i,
      mul_ne_zero (mul_ne_zero hc0 (inv_ne_zero (pow_ne_zero _ hc0))) (Finset.prod_ne_zero_iff.2 fun i _ => hs0 i), ?_⟩
    funext c
    have hd := dec c Finset.univ
    simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin] at hd
    have hu : ∏ i, x (update c0 i (c i)) = (∏ i, s i) * ∏ i, θ (τ i) (c i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have := congrFun (hs i) (c i)
      simpa using this
    rw [Pi.smul_apply, smul_eq_mul]
    show x c = _ * ∏ i, θ (w747853 e i (w399838.U.w283160 e τ)) (c i)
    simp only [w003188]
    rw [← mul_inv_cancel_right₀ (pow_ne_zero j hc0) (x c), hd, hu]
    ring

end

theorem w070002 : w399838.U.w802107 := by
  intro D E j e C w857491 W K hK w930635 hW
  have hM := (C.base 3 (by norm_num) (by norm_num)).1.model
  obtain ⟨w942810, hM'⟩ := w786290 e w857491 (C.θ 3) (C.𝒯 3) hM
  have w456038 := w810138.F.w423534 w810138.F.w530050
  have w595371 := w810138.F.w785560 w456038 w810138.F.w282834
  have p2 := w810138.F.w838463 w456038 w810138.F.w282834 w595371 w810138.F.w386771 (w810138.F.w523549 w810138.F.w094303)
  have n1 := (w810138.F.w840169 _ _ _ (w595371 _ _ _ _ _ hM).1).2.2.2.2
  have w570428 := (w810138.F.w840169 _ _ _ (w595371 _ _ _ _ _ hM').1).2.2.2
  have H : w299695.U.w802107.w947202 D.X (C.θ 3) E.X (w399838.U.v458770 e (C.θ 3)) (w810138.F.w989219 D.X (w810138.F.w357546 (C.θ 3)))
      (w810138.F.dim D.X (w810138.F.w357546 (C.θ 3))) (w810138.F.w989219 E.X (w810138.F.w357546 (w399838.U.v458770 e (C.θ 3))))
      (w810138.F.dim E.X (w810138.F.w357546 (w399838.U.v458770 e (C.θ 3)))) (w399838.U.w283160 e) id := by
    refine ⟨fun W K a b => ((p2 _ _ _ _ _ hM).1 W K a b).imp fun p c => ⟨c.1, fun τ h => (c.2 h).2⟩,
      fun W a => ⟨a.2.1, a.1⟩, fun W d a b => ?_, hM.ne, (w810138.F.w282834 _ _ _ _ _ hM').1,
      fun W W' a => (w570428.2 W a).2 W', fun τ h => ⟨(w857491.2.1 τ).2 h, fun c => ?_⟩, Function.surjective_id⟩
    · have h := (n1 W a).1.1
      rw [b] at h
      obtain ⟨c, c1, c2⟩ := h
      exact ⟨c (Fin.last d).castSucc, (c2 _).1, lt_of_lt_of_le (c1 (Fin.castSucc_lt_last _)) (c2 _).2,
        (n1 _ (c2 _).1).1.2 ⟨c ∘ Fin.castSucc, c1.comp Fin.strictMono_castSucc, fun i =>
          ⟨(c2 _).1, c1.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))⟩⟩⟩
    · show (∏ i, C.θ 3 (w747853 e i (w399838.U.w283160 e τ)) (c i)) = _
      simp only [w003188, id]
  obtain ⟨p, h1, h2, Y, h3, h4⟩ := H.v044035 hW K
  exact ⟨p, h1, h2, h4.trans (w570428.1 _ _ h3)⟩

end w399838.U.v129527

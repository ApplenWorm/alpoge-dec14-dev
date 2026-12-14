module

public import P.M03078
public import P.M27731

@[expose] public section

open Finset Filter Topology

namespace w357961

open w080086

noncomputable def w339124 (l : w651222) : v297605 := EuclideanSpace.single l.1 (if l.2 then 1 else -1)

namespace w372599

variable {m : ℕ}

def w366629 (m : ℕ) (e b : Bool) : w566519 m := v394629 m (!b) (e != b)

def v930599 (m : ℕ) (A : Type) [DecidableEq A] : (w566519 m → Bool → A) → ℚ := w372561 (w366629 m) fun _ => A

def v466245 (m : ℕ) (A B : Type) [DecidableEq A] [DecidableEq B] : (w566519 m → (v879065 (2 * m) → A) × (Bool → B)) → ℚ :=
  w595371 (push w545243 (v094498 (2 * m) A)) (v930599 m B)

section
variable {P A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem w746545 [Nonempty A] (F : v412880 (w566519 m)) :
    F.val (w156992 (v930599 m A) id) = w461774 F.d * Real.log (Fintype.card A) := by
  rw [v930599, F.w372561]
  simp only [Fintype.sum_bool, w366629, w461774, id]
  simp only [Bool.not_false, Bool.not_true, Bool.bne_false, bne_self_eq_false, Bool.bne_true]
  ring

theorem w067338 [Nonempty A] {g : ℕ} (F : v412880 P) (y : v879065 g → P) :
    ∑ e : Fin 2 × Fin g, F.d (y (e.1, false, e.2)) (y (e.1, true, e.2)) * Real.log (Fintype.card A) ≤
      F.val (w156992 (v094498 g A) y) := by
  rw [← F.w372561 (fun (e : Fin 2 × Fin g) b => ((e.1, b, e.2) : v879065 g)) (fun _ => A) y]
  refine F.v163401 (v949032.sub' (fun e z => z (e.1, e.2.2)) fun z => ?_) y
  simp only [w372561, v094498, Prod.forall]
  exact if_congr (forall₂_congr fun _ _ => eq_comm) rfl rfl

theorem w040515 (hm : 0 < m) (i : Fin 2) (j : Fin (2 * m)) :
    dist (w301100 (w545243 (i, false, j))) (w301100 (w545243 (i, true, j))) = 2 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  fin_cases i <;> simp [w301100, w545243, Real.dist_eq] <;> field_simp <;> ring

theorem w732815 (hm : 0 < m) (a b : Bool) :
    dist (w301100 (v394629 m a b)) (w301100 (v394629 m (!a) (!b))) = 4 * √2 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have : 4 * √2 * (4 * √2) = 32 := by nlinarith
  rw [this]
  cases a <;> cases b <;> simp [w301100, v394629, Real.dist_eq, mul_div_assoc, div_self hm'] <;> norm_num

theorem w013931 [Nonempty A] [Nonempty B] (hm : 0 < m) (F : Flat) :
    8 * m * Real.log (Fintype.card A) + 8 * √2 * Real.log (Fintype.card B) ≤
      (F.v663963 w301100).val (w156992 (v466245 m A B) id) := by
  have h1 : v094498 (2 * m) A ≠ 0 := fun h => by
    simpa [v094498] using congrFun h fun _ => Classical.arbitrary A
  have h2 : v930599 m B ≠ 0 := fun h => by
    simpa [v930599, w372561] using congrFun h fun _ _ => Classical.arbitrary B
  rw [v466245, v412880.mul _ _ _ _ (w081962 h1 _) h2, w746545, v412880.push']
  refine add_le_add (le_trans (le_of_eq ?_) (w067338 _ _)) (le_of_eq ?_)
  · simp only [v412880.w153851, F.w749239, Function.comp, id, w040515 hm]
    simp
    ring
  · have h3 := w732815 hm true true
    have h4 := w732815 hm true false
    simp only [Bool.not_true, Bool.not_false] at h3 h4
    simp only [w461774, v412880.w153851, F.w749239, h3, h4]
    ring

end

section
variable {Q : Type} [Fintype Q]

theorem w474459 [Nonempty Q] (D : (w651222 → Q) → ℚ) : ∃ D' : (w651222 → Q) → ℚ, Integral D' ∧ D' ≠ 0 ∧
    ∀ (P : Type) (F : v412880 P) (y : w651222 → P), F.val (w156992 D' y) = F.val (w156992 D y) := by
  by_cases hD : D = 0
  · refine ⟨fun _ => 1, fun _ => ⟨1, by simp⟩, fun h => by simpa using congrFun h fun _ => Classical.arbitrary Q,
      fun P F y => ?_⟩
    rw [hD, F.zero]
    refine le_antisymm ?_ (F.v479103 _)
    have h := F.v163401 (S := fun _ : w651222 → Q => 1) (T := w472680 (A := Unit) univ)
      (v949032.sub' (fun _ _ => ()) fun _ => by simp [w472680]) y
    simpa [F.v791575] using h
  · obtain ⟨q, hq, hint⟩ := w078311 D
    have hq' : (q : ℚ) ≠ 0 := by positivity
    exact ⟨_, hint, smul_ne_zero hq' hD, fun P F y => F.smul hq' D y⟩

def v205952 (m : ℕ) (D : (w651222 → Q) → ℚ) : (w566519 m → Σ _ : w379801 (2 * m), w651222 → Q) → ℚ :=
  w264436 (X := fun (_ : w379801 (2 * m)) (_ : w566519 m) => w651222 → Q) fun α => push (target α) D

theorem w477888 {D : (w651222 → Q) → ℚ} (h : Integral D) : Integral (v205952 m D) :=
  Integral.w264436 fun _ => h.push _

theorem w149805 (hm : 0 < m) {D : (w651222 → Q) → ℚ} (h : D ≠ 0) : v205952 m D ≠ 0 :=
  (w356815.w189308 _ fun _ => ⟨0, by omega⟩).v163401.v915263 (w081962 h _)

theorem w465676 (F : v412880 (w566519 m)) (D : (w651222 → Q) → ℚ) (α : w379801 (2 * m)) :
    F.val (w156992 D (target α)) ≤ F.val (w156992 (v205952 m D) id) := by
  refine le_trans (le_of_eq ?_) (F.w072943 _ id α)
  rw [F.push']
  rfl

theorem w934271 (hm : 0 < m) (α : w379801 (2 * m)) (l : w651222) :
    w301100 (target α l) = w339124 l + WithLp.toLp 2 fun i => (α i : ℝ) / m - 1 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  ext i
  obtain ⟨i', b⟩ := l
  by_cases h : i = i'
  · subst h
    cases b <;> simp [w301100, target, w339124] <;> field_simp <;> ring
  · simp [w301100, target, w339124, h]
    field_simp
    ring

end

def w168261 (m : ℕ) : Finset (w566519 m × w566519 m) :=
  {e | e.1 ≠ e.2 ∧ ∀ a b, e ≠ (v394629 m a b, v394629 m (!a) (!b))}

noncomputable def w539099 (e : w566519 m × w566519 m) : ℝ := dist (w301100 e.1) (w301100 e.2)

theorem w922022 (hm : 0 < m) : ∀ e ∈ w168261 m, 0 < w539099 e := by
  intro e he
  refine dist_pos.2 fun h => (mem_filter.1 he).2.1 (funext fun i => Fin.ext ?_)
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have : (e.1 i : ℝ) / m - 2 = (e.2 i : ℝ) / m - 2 := congrArg (fun p : v297605 => p i) h
  exact_mod_cast (div_left_inj' hm').1 (sub_left_injective this)

theorem w252978 (hm : 0 < m) : (w168261 m).Nonempty := by
  refine ⟨(fun _ => ⟨1, by omega⟩, fun _ => 0), mem_filter.2 ⟨mem_univ _, fun h => ?_, fun a b h => ?_⟩⟩
  · simpa using congrArg Fin.val (congrFun h 0)
  · have := congrArg Fin.val (congrFun (congrArg Prod.fst h) 0)
    cases a <;> simp [v394629] at this
    omega

theorem w857166 (F : v412880 (w566519 m)) {s : ℝ} (hs : 0 < s) (h : ∀ e ∈ w168261 m, F.d e.1 e.2 ≤ s * w539099 e) :
    v026118 (F.v563462 s⁻¹ (inv_nonneg.2 hs.le)).d := by
  intro p q hpq
  rw [v412880.w622924, inv_mul_le_iff₀ hs]
  by_cases hp : p = q
  · rw [hp, F.w471543, dist_self, mul_zero]
  · exact h (p, q) (mem_filter.2 ⟨mem_univ _, hp, hpq⟩)

theorem v733743 (hm : 0 < m) : ∃ c : ℝ, ∀ F : Flat,
    (∀ (Q : Type) [Fintype Q] (D : (w651222 → Q) → ℚ),
      (F.v663963 w301100).val (w156992 (v205952 m D) id) ≤ F.val (w156992 D w339124) + c) ∧
    ∀ u : ℝ, 0 ≤ u → (F.v663963 w301100).val (w156992 (v386819 (w168261 m) w539099 u) id) ≤ u + c := by
  set G : ℝ := ∑ v : w566519 m, dist (w301100 (0 : w566519 m)) (w301100 v)
  set L : ℝ := ∑ e : w566519 m × w566519 m, w539099 e
  have hG : 0 ≤ G := sum_nonneg fun _ _ => dist_nonneg
  have hL : 0 ≤ L := sum_nonneg fun _ _ => dist_nonneg
  have h1 : 0 ≤ Real.log (Fintype.card (w379801 (2 * m))) := Real.log_natCast_nonneg _
  have h2 : 0 ≤ Real.log #(w168261 m) := Real.log_natCast_nonneg _
  refine ⟨G * Real.log (Fintype.card (w379801 (2 * m))) + (L + G * Real.log #(w168261 m)), fun F => ?_⟩
  have hg : (F.v663963 w301100).g (id : w566519 m → w566519 m) ≤ G := by
    simpa [F.w749239] using (F.v663963 w301100).w795586 (id : w566519 m → w566519 m) 0
  refine ⟨fun Q _ D => ?_, fun u hu => ?_⟩
  · refine ((F.v663963 w301100).w044907 _ id (F.v479103 (w156992 D w339124)) fun α => le_of_eq ?_).trans ?_
    · rw [v412880.push', v412880.w772218,
        ← F.v414582 (w156992 D w339124) (WithLp.toLp 2 fun i => (α i : ℝ) / m - 1)]
      congr 2
      exact funext fun l => w934271 hm α l
    · have := mul_le_mul_of_nonneg_right hg h1
      have := mul_nonneg hG h2
      linarith
  · refine ((F.v663963 w301100).v212980 hu hL fun e he => ⟨w922022 hm e he, ?_, ?_⟩).trans ?_
    · exact single_le_sum (f := w539099) (fun _ _ => dist_nonneg) (mem_univ e)
    · rw [v412880.w153851, F.w749239]
      rfl
    · have := mul_le_mul_of_nonneg_right hg h2
      have := mul_nonneg hG h1
      linarith

end w372599

end w357961

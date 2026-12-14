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

def v930599 (m : ℕ) (A : Type) [DecidableEq A] : (w566519 m → Bool → A) → ℚ :=
  w372561 (w366629 m) fun _ => A

def v466245 (m : ℕ) (A B : Type) [DecidableEq A] [DecidableEq B] :
    (w566519 m → (v879065 (2 * m) → A) × (Bool → B)) → ℚ :=
  w595371 (push w545243 (v094498 (2 * m) A)) (v930599 m B)

section
variable {P A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem w746545 [Nonempty A] (F : v412880 (w566519 m)) :
    F.val (w156992 (v930599 m A) id) = w461774 F.d * Real.log (Fintype.card A) := by
  simp [v930599, F.w372561, Fintype.sum_bool, w366629, w461774, add_mul]

theorem w067338 [Nonempty A] {g : ℕ} (F : v412880 P) (y : v879065 g → P) :
    ∑ e : Fin 2 × Fin g,
        F.d (y (e.1, false, e.2)) (y (e.1, true, e.2)) * Real.log (Fintype.card A) ≤
      F.val (w156992 (v094498 g A) y) := by
  have h :=
    F.w372561 (fun (e : Fin 2 × Fin g) (b : Bool) => ((e.1, b, e.2) : v879065 g)) (fun _ => A) y
  exact h.symm.trans_le <| F.v163401 (v949032.sub' (fun (v : v879065 g) x => x (v.1, v.2.2)) fun x =>
    if_congr ⟨fun h i j => (h (i, j)).symm, fun h (e : Fin 2 × Fin g) => (h e.1 e.2).symm⟩
      rfl rfl) y

theorem w040515 (hm : 0 < m) (i : Fin 2) (j : Fin (2 * m)) :
    dist (w301100 (w545243 (i, false, j))) (w301100 (w545243 (i, true, j))) = 2 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
  fin_cases i <;> simp [Fin.sum_univ_two, w301100, w545243, Real.dist_eq] <;> field_simp <;> norm_num

theorem w732815 (hm : 0 < m) (a b : Bool) :
    dist (w301100 (v394629 m a b)) (w301100 (v394629 m (!a) (!b))) = 4 * √2 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  cases a <;> cases b <;> simp [Fin.sum_univ_two, w301100, v394629, Real.dist_eq] <;> field_simp <;>
    norm_num <;> nlinarith

theorem w013931 [Nonempty A] [Nonempty B] (hm : 0 < m) (F : Flat) :
    8 * m * Real.log (Fintype.card A) + 8 * √2 * Real.log (Fintype.card B) ≤
      (F.v663963 w301100).val (w156992 (v466245 m A B) id) := by
  have hl : v094498 (2 * m) A ≠ 0 := fun h => by
    simpa [v094498] using congrFun h fun _ => Classical.arbitrary A
  have hd : v930599 m B ≠ 0 := fun h => by
    simpa [v930599, w372561] using congrFun h fun _ _ => Classical.arbitrary B
  rw [v466245, (F.v663963 w301100).mul _ _ _ (w081962 hl w545243) hd, v412880.push', w746545]
  refine add_le_add ((le_of_eq ?_).trans (w067338 _ _)) (le_of_eq ?_)
  · simp [F.w749239, w040515 hm]
    ring
  · have h1 := w732815 hm true true
    have h2 := w732815 hm true false
    simp only [Bool.not_true, Bool.not_false] at h1 h2
    simp only [w461774, v412880.w153851, F.w749239, h1, h2]
    ring

end

section
variable {Q : Type} [Fintype Q]

theorem w474459 [Nonempty Q] (D : (w651222 → Q) → ℚ) :
    ∃ D' : (w651222 → Q) → ℚ, Integral D' ∧ D' ≠ 0 ∧
    ∀ (P : Type) (F : v412880 P) (y : w651222 → P), F.val (w156992 D' y) = F.val (w156992 D y) := by
  by_cases hD : D = 0
  · subst hD
    refine ⟨fun _ => 1, fun _ => ⟨1, by simp⟩,
      fun h => by simpa using congrFun h fun _ => Classical.arbitrary Q, fun P F y => ?_⟩
    rw [F.zero]
    refine le_antisymm ?_ (F.v479103 _)
    have := F.v163401 (v949032.sub' (S := (fun _ => 1 : (w651222 → Q) → ℚ))
      (T := w472680 (A := Unit) (univ : Finset w651222)) (fun _ _ => ()) fun x => by simp [w472680]) y
    rw [F.v791575] at this
    simpa using this
  · obtain ⟨q, hq, hi⟩ := w078311 D
    have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
    exact ⟨_, hi, smul_ne_zero hq' hD, fun P F y => F.smul hq' D y⟩

def v205952 (m : ℕ) (D : (w651222 → Q) → ℚ) : (w566519 m → Σ _ : w379801 (2 * m), w651222 → Q) → ℚ :=
  w264436 (X := fun (_ : w379801 (2 * m)) (_ : w566519 m) => w651222 → Q) fun α => push (target α) D

theorem w477888 {D : (w651222 → Q) → ℚ} (h : Integral D) : Integral (v205952 m D) := by
  exact Integral.w264436 fun α => h.push (target α)

theorem w149805 (hm : 0 < m) {D : (w651222 → Q) → ℚ} (h : D ≠ 0) : v205952 m D ≠ 0 := by
  have α : w379801 (2 * m) := fun _ => ⟨0, by omega⟩
  exact (w356815.w189308 _ α).v163401.v915263 (w081962 h _)

theorem w465676 (F : v412880 (w566519 m)) (D : (w651222 → Q) → ℚ) (α : w379801 (2 * m)) :
    F.val (w156992 D (target α)) ≤ F.val (w156992 (v205952 m D) id) := by
  exact (F.push' _ _ _).symm.trans_le (F.w072943 (fun α : w379801 (2 * m) => push (target α) D) id α)

theorem w934271 (hm : 0 < m) (α : w379801 (2 * m)) (l : w651222) :
    w301100 (target α l) = w339124 l + WithLp.toLp 2 fun i => (α i : ℝ) / m - 1 := by
  rcases l with ⟨j, _ | _⟩ <;> ext i <;> by_cases hi : i = j <;>
    simp [w301100, target, w339124, hi, EuclideanSpace.single_apply] <;> field_simp <;> ring

end

def w168261 (m : ℕ) : Finset (w566519 m × w566519 m) :=
  {e | e.1 ≠ e.2 ∧ ∀ a b, e ≠ (v394629 m a b, v394629 m (!a) (!b))}

noncomputable def w539099 (e : w566519 m × w566519 m) : ℝ := dist (w301100 e.1) (w301100 e.2)

theorem w922022 (hm : 0 < m) : ∀ e ∈ w168261 m, 0 < w539099 e := by
  intro e he
  simp only [w168261, Finset.mem_filter, Finset.mem_univ, true_and] at he
  refine dist_pos.2 fun h => he.1 (funext fun i => Fin.ext ?_)
  have := congrArg (fun v : v297605 => v i) h
  simp [w301100, hm.ne'] at this
  exact_mod_cast this

theorem w252978 (hm : 0 < m) : (w168261 m).Nonempty := by
  refine ⟨(fun _ => ⟨1, by omega⟩, fun _ => ⟨0, by omega⟩), ?_⟩
  simp only [w168261, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => by simpa [Fin.ext_iff] using congrFun h 0, fun a b h => ?_⟩
  have := congrFun (congrArg Prod.fst h) 0
  cases a <;> simp [v394629, Fin.ext_iff] at this <;> omega

theorem w857166 (F : v412880 (w566519 m)) {s : ℝ} (hs : 0 < s)
    (h : ∀ e ∈ w168261 m, F.d e.1 e.2 ≤ s * w539099 e) :
    v026118 (F.v563462 s⁻¹ (inv_nonneg.2 hs.le)).d := by
  intro p q hpq
  rw [v412880.w622924, inv_mul_le_iff₀ hs]
  by_cases he : p = q
  · subst he
    simp [F.w471543]
  · exact h (p, q) (by simpa [w168261, he] using hpq)

theorem v733743 (hm : 0 < m) : ∃ c : ℝ, ∀ F : Flat,
    (∀ (Q : Type) [Fintype Q] (D : (w651222 → Q) → ℚ),
      (F.v663963 w301100).val (w156992 (v205952 m D) id) ≤ F.val (w156992 D w339124) + c) ∧
    ∀ u : ℝ, 0 ≤ u → (F.v663963 w301100).val (w156992 (v386819 (w168261 m) w539099 u) id) ≤ u + c := by
  set K := ∑ v : w566519 m, dist (w301100 (v394629 m false false)) (w301100 v)
  set L := ∑ e ∈ w168261 m, w539099 e
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => dist_nonneg
  have w262360 : 0 ≤ L := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hS := Real.log_natCast_nonneg (Fintype.card (w379801 (2 * m)))
  have hO := Real.log_natCast_nonneg (w168261 m).card
  refine ⟨K * Real.log (Fintype.card (w379801 (2 * m))) + L + K * Real.log (w168261 m).card,
    fun F => ?_⟩
  have hg : (F.v663963 w301100).g id ≤ K :=
    ((F.v663963 w301100).w795586 id (v394629 m false false)).trans (le_of_eq (by simp [F.w749239, K]))
  have w458523 := mul_nonneg hK0 hO
  have w825365 := mul_nonneg hK0 hS
  refine ⟨fun Q _ D => ?_, fun u hu => ?_⟩
  · have hα : ∀ α : w379801 (2 * m),
        (F.v663963 w301100).val (w156992 (push (target α) D) id) ≤ F.val (w156992 D w339124) := fun α => by
      rw [v412880.push', v412880.w772218]
      simp only [Function.comp_def, id_eq, w934271 hm]
      exact (F.v414582 (w156992 D w339124) _).le
    have h1 := (F.v663963 w301100).w044907 _ id (F.v479103 (w156992 D w339124)) hα
    have := mul_le_mul_of_nonneg_right hg hS
    rw [v205952]
    linarith
  · have h2 := (F.v663963 w301100).v212980 hu w262360 (E := w168261 m) (len := w539099) fun e he =>
      ⟨w922022 hm e he, Finset.single_le_sum (f := w539099) (fun _ _ => dist_nonneg) he,
        by simp [F.w749239, w539099]⟩
    have := mul_le_mul_of_nonneg_right hg hO
    linarith

end w372599

end w357961

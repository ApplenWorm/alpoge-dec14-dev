module
public import P.M91757
public import P.M04182
public import P.M79079
public import P.M30983

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace w920300.Filter.w166840

def w800870 (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) (κ : ℕ) (s : ℝ)
    (a : Fin κ → Fin (i + 1) → ℤ) : ℝ :=
  ∑ k, (∑ m, (v099498 r v h *ᵥ fun l => (a k l : ℝ)) m ^ 2) / (2 * s ^ 2)

theorem w733866 (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) : 0 < sd r v l :=
  lt_of_lt_of_le (by positivity) (w284641 r v l)

theorem w366727 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (a : α → ℝ)
    (f : α → β → γ → ℝ) :
    ∑ x, a x * ∑ y, ∑ z, f x y z = ∑ z, ∑ x, a x * ∑ y, f x y z := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm]
  exact Finset.sum_comm

theorem w674946 {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    Real.log (N * x + 1) ≤ Real.log N + Real.log x + 1 / x := by
  have w595136 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 := hx.ne'
  have w374197 : 0 ≤ (N : ℝ) * x := mul_nonneg (by linarith) hx.le
  have h1 : Real.log (N * x + 1) ≤ Real.log (N * (x + 1)) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have h2 : Real.log (N * (x + 1)) = Real.log N + Real.log (x + 1) :=
    Real.log_mul (by positivity) (by linarith)
  have h3 : Real.log ((x + 1) / x) ≤ (x + 1) / x - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) hx)
  rw [Real.log_div (by linarith) hx0] at h3
  have h4 : (x + 1) / x - 1 = 1 / x := by field_simp; ring
  linarith

theorem w730605 {Ω : Type*} [Fintype Ω] [Nonempty Ω] {r κ : ℕ}
    (T : Ω → Fin κ → Fin (r + 1) → ℤ) {s : ℝ} (hs : 0 < s) (v : Fin 3) {i : ℕ}
    (h : i + 1 ≤ r + 1) :
    w357961.w932335.H (fun ω => fun (k : Fin κ) (m : Fin (i + 1)) => v996149 v (T ω k) (Fin.castLE h m)) ≤
      (∑ ω, ∑ k, (∑ m : Fin (i + 1),
        ((w056814 r v)⁻¹ *ᵥ fun l => (T ω k l : ℝ)) (Fin.castLE h m) ^ 2) / (2 * s ^ 2)) /
        Fintype.card Ω +
      κ * ∑ m : Fin (i + 1),
        Real.log (s * sd r v (Fin.castLE h m) * Real.sqrt (2 * Real.pi) + 1) := by
  classical
  set Y : Ω → Fin κ → Fin (i + 1) → ℤ :=
    fun ω => fun (k : Fin κ) (m : Fin (i + 1)) => v996149 v (T ω k) (Fin.castLE h m) with hY
  have hΦ : ∀ ω, w800870 r v h κ s (Y ω) = ∑ k, (∑ m : Fin (i + 1),
      ((w056814 r v)⁻¹ *ᵥ fun l => (T ω k l : ℝ)) (Fin.castLE h m) ^ 2) / (2 * s ^ 2) := by
    intro ω
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    have e : (fun l => ((Y ω k l : ℤ) : ℝ)) =
        fun l => v996149 v (fun j => (T ω k j : ℝ)) (Fin.castLE h l) := by
      funext l
      exact w264741 v (T ω k) (Fin.castLE h l)
    rw [e, w360421]
  have hdiag : ∀ m, v099498 r v h m m ≠ 0 := fun m => by
    rw [w839308]
    exact one_div_ne_zero (w733866 r v _).ne'
  have hfac : ∀ m : Fin (i + 1), s / |v099498 r v h m m| * Real.sqrt (2 * Real.pi) + 1 =
      s * sd r v (Fin.castLE h m) * Real.sqrt (2 * Real.pi) + 1 := by
    intro m
    rw [w839308, abs_of_pos (one_div_pos.2 (w733866 r v _)), div_div_eq_mul_div, div_one]
  have w737676 : ∀ m : Fin (i + 1), 0 < s / |v099498 r v h m m| * Real.sqrt (2 * Real.pi) + 1 := by
    intro m
    have : 0 ≤ s / |v099498 r v h m m| * Real.sqrt (2 * Real.pi) :=
      mul_nonneg (div_nonneg hs.le (abs_nonneg _)) (Real.sqrt_nonneg _)
    linarith
  set S := Finset.univ.image Y with w677583
  have hS : ∀ ω, Y ω ∈ S := fun ω => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hG := w957276 Y S hS (w800870 r v h κ s)
  have w354342 : ∀ a, Real.exp (-w800870 r v h κ s a) = ∏ k, w942977 (v099498 r v h) s (a k) := by
    intro a
    unfold w800870 w942977
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [neg_div]
  set B := ∏ m, (s / |v099498 r v h m m| * Real.sqrt (2 * Real.pi) + 1) with hB
  have hsum : ∑ a ∈ S, Real.exp (-w800870 r v h κ s a) ≤ B ^ κ := by
    calc ∑ a ∈ S, Real.exp (-w800870 r v h κ s a) = ∑ a ∈ S, ∏ k, w942977 (v099498 r v h) s (a k) :=
          Finset.sum_congr rfl fun a _ => w354342 a
      _ ≤ ∑ a ∈ Fintype.piFinset (fun k => S.image (fun a => a k)),
            ∏ k, w942977 (v099498 r v h) s (a k) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro a ha
            rw [Fintype.mem_piFinset]
            exact fun k => Finset.mem_image_of_mem _ ha
          · intro a _ _
            exact Finset.prod_nonneg fun k _ => (Real.exp_pos _).le
      _ = ∏ k, ∑ b ∈ S.image (fun a => a k), w942977 (v099498 r v h) s b :=
          (Finset.prod_univ_sum _ _).symm
      _ ≤ ∏ _k : Fin κ, B :=
          Finset.prod_le_prod₀ (fun k _ => Finset.sum_nonneg fun b _ => (Real.exp_pos _).le)
            fun k _ => w602545 (v099498 r v h) (fun k l w794563 => w116924 r v h w794563) hdiag hs _
      _ = B ^ κ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpos : 0 < ∑ a ∈ S, Real.exp (-w800870 r v h κ s a) := by
    obtain ⟨ω⟩ := ‹Nonempty Ω›
    exact Finset.sum_pos (fun a _ => Real.exp_pos _) ⟨Y ω, hS ω⟩
  have w463900 : Real.log (∑ a ∈ S, Real.exp (-w800870 r v h κ s a)) ≤
      κ * ∑ m : Fin (i + 1),
        Real.log (s * sd r v (Fin.castLE h m) * Real.sqrt (2 * Real.pi) + 1) := by
    calc Real.log (∑ a ∈ S, Real.exp (-w800870 r v h κ s a)) ≤ Real.log (B ^ κ) :=
          Real.log_le_log hpos hsum
      _ = κ * Real.log B := Real.log_pow _ _
      _ = _ := by
          rw [hB, Real.log_prod fun m _ => (w737676 m).ne']
          congr 1
          exact Finset.sum_congr rfl fun m _ => by rw [hfac m]
  rw [Finset.sum_congr rfl fun ω _ => hΦ ω] at hG
  linarith

theorem w930771 {Ω : Type*} [Fintype Ω] [Nonempty Ω] {r κ : ℕ}
    (T : Ω → Fin κ → Fin (r + 1) → ℤ) {s : ℝ} (hs : 0 < s) :
    ∑ v, v599770 v * ∑ i : Fin r, w357961.w932335.H (fun ω => fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
        v996149 v (T ω k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
      r * ((∑ ω, w297251 r κ (fun k l => (T ω k l : ℝ)) / (2 * s ^ 2)) / Fintype.card Ω) +
      κ * ∑ v, v599770 v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) *
        Real.log (s * sd r v l * Real.sqrt (2 * Real.pi) + 1) := by
  set c : ℝ := (Fintype.card Ω : ℝ) with hc
  let X : Fin 3 → Fin r → Ω → ℝ := fun v i ω => ∑ k, (∑ m : Fin ((i : ℕ) + 1),
      ((w056814 r v)⁻¹ *ᵥ fun l => (T ω k l : ℝ)) (Fin.castLE (Nat.succ_le_succ i.2.le) m) ^ 2) /
        (2 * s ^ 2)
  have w424931 : ∀ v, v599770 v * ∑ i : Fin r, w357961.w932335.H (fun ω => fun (k : Fin κ)
      (l : Fin ((i : ℕ) + 1)) => v996149 v (T ω k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
      v599770 v * ∑ i : Fin r, ((∑ ω, X v i ω) / c + κ * ∑ m : Fin ((i : ℕ) + 1),
        Real.log (s * sd r v (Fin.castLE (Nat.succ_le_succ i.2.le) m) *
          Real.sqrt (2 * Real.pi) + 1)) := by
    intro v
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => w730605 T hs v (Nat.succ_le_succ i.2.le)) (w008539 v).le
  refine (Finset.sum_le_sum fun v _ => w424931 v).trans (le_of_eq ?_)
  have w167635 : ∀ ω, ∑ v, v599770 v * ∑ i : Fin r, X v i ω =
      r * (w297251 r κ (fun k l => (T ω k l : ℝ)) / (2 * s ^ 2)) := by
    intro ω
    simp only [X]
    rw [w366727]
    unfold w297251
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : ∀ v, v599770 v * ∑ i : Fin r, (∑ m : Fin ((i : ℕ) + 1),
        ((w056814 r v)⁻¹ *ᵥ fun l => (T ω k l : ℝ)) (Fin.castLE (Nat.succ_le_succ i.2.le) m) ^ 2) /
          (2 * s ^ 2) = v599770 v * (∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) *
            ((w056814 r v)⁻¹ *ᵥ fun l => (T ω k l : ℝ)) l ^ 2) / (2 * s ^ 2) := by
      intro v
      rw [← Finset.sum_div,
        w511748 r (fun l => ((w056814 r v)⁻¹ *ᵥ fun l => (T ω k l : ℝ)) l ^ 2), mul_div_assoc]
    rw [Finset.sum_congr rfl fun v _ => e v, ← Finset.sum_div, w057003]
    ring
  have w850081 : ∑ v, v599770 v * ∑ i : Fin r, (∑ ω, X v i ω) / c =
      r * ((∑ ω, w297251 r κ (fun k l => (T ω k l : ℝ)) / (2 * s ^ 2)) / c) := by
    have e : ∀ v, v599770 v * ∑ i : Fin r, (∑ ω, X v i ω) / c =
        (v599770 v * ∑ i : Fin r, ∑ ω, X v i ω) / c := by
      intro v
      rw [← Finset.sum_div, mul_div_assoc]
    rw [Finset.sum_congr rfl fun v _ => e v, ← Finset.sum_div, w366727 v599770 X,
      Finset.sum_congr rfl fun ω _ => w167635 ω, ← Finset.mul_sum, mul_div_assoc]
  have e2 : ∀ v, v599770 v * ∑ i : Fin r, ((∑ ω, X v i ω) / c + κ * ∑ m : Fin ((i : ℕ) + 1),
      Real.log (s * sd r v (Fin.castLE (Nat.succ_le_succ i.2.le) m) *
        Real.sqrt (2 * Real.pi) + 1)) =
      v599770 v * ∑ i : Fin r, (∑ ω, X v i ω) / c + κ * (v599770 v * ∑ l : Fin (r + 1),
        ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (s * sd r v l * Real.sqrt (2 * Real.pi) + 1)) := by
    intro v
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      w511748 r (fun l => Real.log (s * sd r v l * Real.sqrt (2 * Real.pi) + 1))]
    ring
  rw [Finset.sum_congr rfl fun v _ => e2 v, Finset.sum_add_distrib, w850081, ← Finset.mul_sum]

end w920300.Filter.w166840

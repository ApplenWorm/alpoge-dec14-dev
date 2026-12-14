import P.M08444
import P.M34259

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial w949381 w949381.w576900 w439130.E.w735106.w183993
open w439130.E.w735106 (w056039 w568198 w582906 w927159 w093005 w183838 v931748 w049056 w067364 w713174 w754557 w737806 w811319 w161995 w482709 w438915 w892533 w768393)

theorem w376617 : w594122 := by
  classical
  intro hH hΦ hB _ hP hR ι κ _ _ n s k hn w905775 τ u p _ ρ E hτ hρ
  rintro _ ⟨B, w536209, rfl⟩ A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have law := hH ι Unit (m + 1) s k hn τ p (w080701.w702044 p)
  have w721806 := fun l => w439130.E.w735106.w118186.w002612 (m + 1) k τ l (hτ l).2
  have hw : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (w927159 (m + 1) k τ) a ≤ E i := fun i => (hρ i).2.1
  obtain ⟨dA, w312707⟩ := (hΦ ι Unit (m + 1) s k hn τ p (w080701.w702044 p) A).2.2.1 k (((m + 1 + 1) * k ^ 2 : ℕ) * k) hA
    (w606670.2 fun a ha => (w946431 (ω' := fun _ => (((m + 1 + 1) * k ^ 2 : ℕ) : ℝ))
      (fun l => Nat.cast_le.2 (w721806 l)) a).trans (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (w606670.1 hA a ha) (Nat.cast_nonneg _))
        simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => by ring))
  have fac := w188078 (r := w754248 p (m + 1) (w126728 (s := s) (m + 1) k τ E ρ u)) (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (hρ i).2.2.trans (le_of_eq (by ring)))
    (fun i => hB ι Unit (m + 1) s k τ p (w080701.w702044 p) (E i)) (hR ι κ (m + 1) s k τ u p ρ E hw)
  have phi := hP ι κ (m + 1) s k hn τ u p ρ E hw
  have w654594 : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤ w438915 (m + 1) k := by
    have w857491 : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := w857491 4 (by norm_num)
    have h3 := w857491 3 (by norm_num)
    have h4 := w857491 1 (by norm_num)
    rw [w438915, w582906]
    nlinarith
  have w641148 : 2 * k ≤ w093005 k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [w093005]
    omega
  generalize w049056 (s := s) (φ := Unit) p (w080701.w702044 p) (m + 1) k τ = Φ at dA w312707 phi ⊢
  generalize hz : (Sum.elim (fun i => w892533 (ι := ι) (φ := Unit) (s := s) p (w080701.w702044 p) (m + 1) (E i))
    fun i => WittVector.map (w754557 (w080701.w702044 p) (m + 1) m.succ_pos).toRingHom
      (w754248 p (m + 1) (w126728 (s := s) (m + 1) k τ E ρ u) (.inl i))) = z at fac
  have e : Φ (ev (w080701.w702044 p) _ (w754248 p (m + 1) ρ) B) = ev (w080701.w702044 p) (fun _ : κ ⊕ κ => m + 1) z
      (ev (w080701.w702044 p) _ (fun i => w317477 p (fun _ : κ ⊕ κ => m + 1) (w080701.w702044 p) (.inl i) *
        w317477 p (fun _ : κ ⊕ κ => m + 1) (w080701.w702044 p) (.inr i)) B) := by
    rw [w968919, w968919]
    refine DFunLike.congr_fun (w480998 fun i => ?_) B
    have t := fun y => w920867 (K := w080701.w702044 p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := w548559.w763967.2 fun j hj => (phi i j (Nat.lt_succ_of_le hj)).1
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (eval₂ (WittVector.map C) (w768393 p (w080701.w702044 p) (m + 1))
          (w195741 (s := s) (w927159 (m + 1) k τ) (E i) (ρ i))) :=
      w548559.w763967.2 fun j hj => by rw [← hz]; exact (phi i j (Nat.lt_succ_of_le hj)).2
    refine t1.trans ?_
    simp only [w300491.map] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, w512847⟩ : ∃ Z : Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) fun _ : w056039 ι Unit s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ w271546 p _ _ (w183838 (m + 1) k τ) (w438915 (m + 1) k) ∧ v931748 p _ (m + 1) k hn τ (w438915 (m + 1) k) (X * Φ A) ∈
        w783971 p _ (m + 1) (w093005 k) (w754248 p (m + 1) (w126728 (s := s) (m + 1) k τ E ρ u)) *
          w271546 p _ _ 1 (2 * (w438915 (m + 1) k : ℝ)) :=
    ⟨(w271546 p _ _ (w183838 (m + 1) k τ) (w438915 (m + 1) k) ⊓
      (w783971 p _ (m + 1) (w093005 k) (w754248 p (m + 1) (w126728 (s := s) (m + 1) k τ E ρ u)) *
        w271546 p _ _ 1 (2 * (w438915 (m + 1) k : ℝ))).comap ({
          toFun := v931748 p _ (m + 1) k hn τ (w438915 (m + 1) k)
          map_add' := fun F G => (law _ 0 F G).2.2.1
          map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[w080701.w702044 p] _)).comap
      (LinearMap.mulRight _ (Φ A)), fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← w512847, e]
  refine w576900.v797687 _ fun a ha => ?_
  have lo := w910113.1 (w260989 w536209).1 a ha
  have hi := w606670.1 (w260989 w536209).2 a ha
  obtain ⟨N, β, a', e1, e2, w694113, w033666, w574061, w727708⟩ := fac a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have w450000 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * ((2 : ℕ) * (k : ℝ)) :=
    ((div_le_iff₀ hp).2 w033666).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have w570428 := mul_le_mul_of_nonneg_left hi m0
  have w812146 := (Nat.cast_le (α := ℝ)).2 w654594
  have w087246 : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have w105579 : (0 : ℝ) ≤ m * k := by positivity
  push_cast at n1 w570428 w812146 dA w312707 hi
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * w438915 (m + 1) k = N + N' := Nat.exists_eq_add_of_le (by
    have : (N : ℝ) ≤ w438915 (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
    rw [mul_comm]
    exact_mod_cast this)
  have w074350 : (N' : ℝ) / (p : ℝ) ^ m = w438915 (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have w247127 := w104432 e2
  have w187560 : β * Φ A ∈ w271546 p _ _ (w183838 (m + 1) k τ) (N' / (p : ℝ) ^ m) := w288042 (by linarith) (w294710 w574061 dA)
  rw [w512847, e1, mul_assoc]
  refine ⟨w288042 (by linarith) (w294710 (w321457.1 w247127) w187560), ?_⟩
  rw [v931748, Nat.add_sub_cancel, hN', (law N N' _ _).1 w247127 (w321457.2 w187560), (law N 0 0 _).2.2.2.2.2.2.2.2 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨w910113.2 fun x hx => ?_, w606670.2 fun x hx => ?_⟩, rfl⟩
    (w288042 ?_ ((law N' 0 _ 0).2.2.2.2.2.1 _ (w294710 w727708 w312707)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), w694113]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), w694113]
    refine ((w946431 (fun l => ?_) a).trans hi).trans (by exact_mod_cast w641148)
    unfold w502878
    split_ifs <;> simp
  · rw [Nat.add_sub_cancel]
    linarith

end w439130.w906888.w735106

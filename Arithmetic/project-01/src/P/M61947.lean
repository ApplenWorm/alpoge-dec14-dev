import P.M62711
import P.M45566
set_option autoImplicit false

open w249175 Matrix in
theorem w249175.P.w718030 (w661475 : w249175.w573538) (hk : w249175.w678707) (w553964 : w249175.w062234) (w814753 : w249175.w435170) : w249175.w245643 := by
  classical
  intro ι T D _ _ _ k R β x ξ τ M H ⟨u, r, F, G, hH, nz, hy⟩
  have c0 : 0 ≤ ht (co F G) := (hk _ _ (co F G) (co F G)).1
  refine ⟨c0.trans hH, fun m a => ?_⟩
  obtain ⟨Δ, w024994, -, hΔ⟩ := w814753 ι ι (Fin r) R 4 β F G (by have := M.le.1; omega) nz
  obtain ⟨o, n, t, n0, nR, h1, h2⟩ := M.tor.w429416
  have l1 : n ≤ w731930 2 R := nR.trans ((Nat.le_add_right _ _).trans (w661475.2.1 2 R))
  have w079641 : w731930 2 R ≤ w731930 3 R := w661475.1 2 3 R R (by omega) le_rfl
  generalize w731930 2 R = N at hΔ l1 w079641
  generalize w731930 3 R = N' at w079641 ⊢
  obtain ⟨l, hl⟩ : ∃ l, u (Pi.single o 1) l ≠ 0 := Function.ne_iff.1 ((LinearEquiv.map_ne_zero_iff u).2 fun e => by simpa using congrFun e o)
  have w598952 : co F G ≠ 0 := fun e => one_ne_zero (congrFun e none)
  refine w434997.v952775 n0 l1 w079641 c0 hH (w553964 _ _ _ _ (co F G) (co F G) (Δ * (n * u (Pi.single o 1) l) ^ 3) 3 N (n ^ 3 * N)
    (mul_ne_zero w024994 (pow_ne_zero 3 (mul_ne_zero (Nat.cast_ne_zero.2 n0.ne') hl))) w598952 w598952 (mul_pos (pow_pos n0 3) (n0.trans_le l1)) fun v => ?_)
  have m0 : ∀ {α : Type} (y : α → Q), 0 ≤ v558972 v y := fun y => Real.iSup_nonneg fun _ => v.nonneg _
  have w579066 : ∀ C, 0 ≤ wt v C := fun C => by unfold wt; split_ifs <;> positivity
  have w492572 : 0 ≤ wt v N * v558972 v (co F G) ^ N := mul_nonneg (w579066 N) (pow_nonneg (m0 _) N)
  have w456038 := w434997.w059429 (fun b => v558972 v (u (ξ b))) (v Δ) _ (fun _ => m0 _) (v.nonneg Δ) w492572
    (fun b => ((M.tor.fin b).image fun y => v558972 v (u y)).subset (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, rfl⟩)) fun b => by
      by_cases e : u (ξ b) = 0
      · have : v558972 v (u (ξ b)) = 0 := by rw [e]; simp [v558972]
        show v Δ * v558972 v (u (ξ b)) ^ 4 ≤ _
        rw [this, zero_pow (by norm_num),     mul_zero]
        exact mul_nonneg w492572 (m0 _)
      · have := (hΔ v).2 _ e (hy b).1
        rwa [(hy b).2] at this
  have w247127 : wt v (n ^ 3 * N) = wt v n ^ 3 * wt v N := by unfold wt; split_ifs <;> simp
  have c1 : 1 ≤ v558972 v (co F G) := Finite.le_ciSup_of_le none (map_one v).ge
  have w352017 : 0 ≤ wt v n ^ 3 * (wt v N * v558972 v (co F G) ^ N) := mul_nonneg (pow_nonneg (w579066 n) 3) w492572
  rw [w247127, mul_assoc (wt v n ^ 3)]
  refine le_trans (w434997.v281426 v _ _ _ w352017 fun p => ?_) (le_mul_of_one_le_right w352017 c1)
  obtain ⟨b, w183258, w856923, e⟩ := h1 (a p.1) p.2
  obtain ⟨ζ, hζ, e1, e2⟩ := h2 b
  show _ * v (ξ (a p.1) p.2) ^ 3 ≤ _
  rw [e, map_mul v w183258, w434997.v485831 v w856923, one_mul]
  have := w434997.v122109 v n0 u o l (fun j => ξ (b + t j)) ζ (ξ b o) Δ _ hζ e1 e2 fun j => w456038 (b + t j)
  first | exact this | (unfold wt; convert this)

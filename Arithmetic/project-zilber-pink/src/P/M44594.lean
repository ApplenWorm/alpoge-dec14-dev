import P.M06120
import P.M14512

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w387038
open w581521 w581521.L Matrix Complex Filter Topology Metric MvPolynomial
open w581521.v783488 (v511422 w129407)
open w581521.v783488.w505966 (w887782)

theorem hom {r d : ℕ} {P : MvPolynomial (Fin r) ℂ} (h : P.IsHomogeneous d) (c : ℂ) (x : V r) :
    eval (fun i => c * x i) P = c ^ d * eval x P := by
  simp only [eval_eq', mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : ∑ i, m i = d := by rw [← h (mem_support_iff.1 hm)]; simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [this]; ring
theorem v952775 {b : ℕ} (h : w524132 b) : 2 ^ (400 * b) ≤ A 1 b := by
  have := Nat.two_mul_sq_add_one_le_two_pow_two_mul (b / 2 + 1)
  have l : 2 ^ (2 * (b / 2 + 1)) ≤ 2 ^ (b + 5) := Nat.pow_le_pow_right two_pos (by omega)
  have : 400 * b ≤ 2 * (b / 2 + 1) ^ 2 := by
    have a : b ≤ 2 * (b / 2 + 1) := by omega
    have c : 400 ≤ b / 2 + 1 := by unfold w524132 at h; omega
    nlinarith [Nat.mul_le_mul c a]
  exact (Nat.pow_le_pow_right two_pos (by omega)).trans (N.w641148 b)
theorem w600072 {b c j : ℕ} {x : ℝ} (h : 1 ≤ b) (l : b ≤ c) (l' : j ≤ c) (x0 : 0 ≤ x) : (b * (1 + x)) ^ j ≤ w857491 c x := by
  have : (1 : ℝ) ≤ b := by exact_mod_cast h
  have : (b : ℝ) ≤ c := by exact_mod_cast l
  exact (pow_le_pow_right₀ (by nlinarith) l').trans (pow_le_pow_left₀ (by positivity) (by gcongr) _)
variable {D : w063846}
theorem w482450 (K : w240050.w151962 D) {β : ℂ → w295602 D.n ℝ} (m : ∀ᶠ u in 𝓝 0, β u ∈ D.X) (a : AnalyticAt ℂ (fun u => D.co D.y₀ (β u)) 0) :
    DifferentiableAt ℂ (fun u => K.cd (β u)) 0 :=
  ((w240050.w298079.v599770 K).differentiableAt.comp 0 a.differentiableAt).congr_of_eventuallyEq (m.mono fun u hu => by
    show K.cd (β u) = w240050.w298079.v599770 K (D.co D.y₀ (β u)); rw [← (K.bij.2 _ hu).2.2, w240050.w298079.w587547])

theorem w676138 (ch : N.w722121) (w109143 : N.w781405) (w457948 : v783488.v824674) (wo : v783488.w580855) (w040329 : w240050.w650551) : w846000 := by
  intro D K M b k r θ J hb w942729 w320304 w450000 w091031 w744003 w357546 full nu W
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have wf : D.w387038 M ((k + 1) * (K.N + 1) + 1) (w696482 K θ J) := by rw [mul_comm]; exact wo D K.tow122178 M _ _ fun i => w357546 (J i)
  refine ⟨wf, ?_⟩
  have w388893 : 65536 ≤ b := hb
  have N := (w880545 K).trans w942729.1
  have n := w942729.1
  obtain ⟨s, w582664, h1, sU, sZ, sh, co, ht, nz, hd⟩ := w370779 K J w457948 (by omega) w942729.1 w320304 w091031 (fun i => (w357546 i).1) wf.1 nu
  obtain ⟨e, Ψ, m1, w066881, w894543, w258653, w743280⟩ := w320304.mid
  have m : w698470 e Ψ := ⟨m1, w066881, w894543, w258653⟩
  have w128421 : (b : ℝ) ≤ s.b := by rw [w582664]; exact_mod_cast b.le_succ
  obtain ⟨w391106, cG, w667526, w752463, w752123⟩ := w305914 K (ε := e) (Ψ := Ψ) (by omega) (by omega) (by omega) (fun i j l => by
    rw [norm_intCast]; exact le_trans (by exact_mod_cast w942729.2 i j l) w128421) (fun i p => ⟨(w320304.sz.2 i p).1.trans w128421,
      (w320304.sz.2 i p).2.trans w128421⟩) (fun i j => ⟨(w743280 i j).1.trans w128421, (w743280 i j).2.trans w128421⟩) co ht hd
  have U : ∀ v, v ∈ s.U ↔ v ∈ K.Ω ∧ v229546 K (k + 1) θ J (K.pt v) ≠ 0 := fun v => by rw [sU]; rfl
  have w441057 : ∀ y ∈ D.X, v229546 K (k + 1) θ J y ≠ 0 → K.cd y ∈ s.U := fun y hy h =>
    (U _).2 ⟨(K.bij.2 y hy).1, by rwa [(K.bij.2 y hy).2.1]⟩
  have w121314 : ∀ y ∈ {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}, K.cd y ∈ s.U := fun y h =>
    w441057 y h.1 (mul_ne_zero h.2.1 (pow_ne_zero _ h.2.2))
  have P := fun v w573381 => v749107 K w109143 m (nz v w573381)
  have w426023 : ∀ γ ∈ D.w499190 M, ∀ y ∈ D.X, v089970 γ y ∈ D.X ∧ D.w825404 (w964983.v930430 D γ) y ≠ 0 ∧ v229546 K (k + 1) θ J (v089970 γ y) =
      D.w825404 (w964983.v930430 D γ) y ^ ((k + 1) * ((k + 1) * (K.N + 1) + 1 + 1)) * v229546 K (k + 1) θ J y := fun γ g y hy => by
    obtain ⟨w617143, -, w209388⟩ := w964983.P.w611667 (v783488.w851393.w206181 g)
    refine ⟨(w209388 y hy).1, w240050.w298079.w399002 ch w109143 hy w617143 (w209388 y hy), ?_⟩
    rw [v229546, v229546, wf.2 γ g y hy, show θ (v089970 γ y) (J 0) = _ from (w357546 (J 0)).2 γ g y hy, w964983.v930430]; ring
  have mv : ∀ γ ∈ D.w499190 M, ∃ z, (∀ v ∈ s.U, K.cd (v089970 γ (K.pt v)) ∈ s.U ∧ ((w964983.v930430 D γ - 1) ^ 3 = 0 → z = w964983.v930430 D γ) ∧
      w123711 K (v594492 K θ J) e (K.cd (v089970 γ (K.pt v))) = z * w123711 K (v594492 K θ J) e v ∧
      w487802 K (v594492 K θ J) e Ψ (K.cd (v089970 γ (K.pt v))) * z = w487802 K (v594492 K θ J) e Ψ v ∧ zᵀ * w825663 D.L ℂ * z = w825663 D.L ℂ) ∧
      ∀ v ∈ s.U, ∀ q, w131897 K (v594492 K θ J) e Ψ (K.cd (v089970 γ (K.pt v))) q = w131897 K (v594492 K θ J) e Ψ v q := fun γ g => by
    have a := v783488.w851393.w206181 g
    have w617143 := (w964983.P.w611667 a).1
    have u := mul_nonsing_inv _ w617143.1
    have w714672 : ∀ v ∈ s.U, K.cd (v089970 γ (K.pt v)) ∈ s.U := fun v w573381 => by
      obtain ⟨w630743, w367541, w030712⟩ := w426023 γ g _ (K.bij.1 v ((U v).1 w573381).1).1
      exact w441057 _ w630743 (w030712 ▸ mul_ne_zero (pow_ne_zero _ w367541) ((U v).1 w573381).2)
    have w109547 : ∀ q : Fin K.N, ∀ x ∈ D.X, θ (v089970 γ x) (J q.succ) / θ (v089970 γ x) (J 0) = θ x (J q.succ) / θ x (J 0) := fun q x hx => by
      rw [show θ (v089970 γ x) (J 0) = _ from (w357546 _).2 γ g x hx, show θ (v089970 γ x) (J q.succ) = _ from (w357546 _).2 γ g x hx]
      exact mul_div_mul_left _ _ (pow_ne_zero _ (w426023 γ g x hx).2.1)
    have δ := fun v (w573381 : v ∈ s.U) => @v231836 D K (v594492 K θ J) v _ (K.w499379 γ a v ((U v).1 w573381).1).differentiableAt
      (fun q => ((ht q).w464246 _ (w714672 v w573381)).differentiableAt) (by
        filter_upwards [K.op.1.mem_nhds ((U v).1 w573381).1] with w hw q
        have hx := (K.bij.1 w hw).1
        rw [v594492, (K.bij.2 _ (w426023 γ g _ hx).1).2.1, w109547 q _ hx, v594492]) (nz v w573381) (nz _ (w714672 v w573381))
    have w302158 : ∀ v ∈ s.U, w743629 K (v594492 K θ J) (K.cd (v089970 γ (K.pt v))) = w964983.v930430 D γ * w743629 K (v594492 K θ J) v := fun v w573381 =>
      w527896 K w109143 w040329 (τ := fun q y => θ y (J q.succ) / θ y (J 0)) a w109547 ((U v).1 w573381).1 (fun q => (ht q).w464246 v w573381) fun q => (ht q).w464246 _ (w714672 v w573381)
    have w072722 := fun v (w573381 : v ∈ s.U) => rel K m (P v w573381) (P _ (w714672 v w573381)) w617143.2 u (by
      rw [w433438 (w747124 K).1, w433438 (w747124 K).1, Matrix.mul_assoc, Matrix.mul_assoc]; exact w302158 v w573381) (by
      rw [v102015 K w109143 (w391106.w293545 (w714672 v w573381)) (nz _ (w714672 v w573381)), v102015 K w109143 (w391106.w293545 w573381) (nz v w573381), mulVec_smul, mulVec_sum]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [δ v w573381 (w398810 K w109143 (d := 0) (w391106.w293545 w573381)).1 (w398810 K w109143 (d := 0) (w391106.w293545 (w714672 v w573381))).1
        (mem_of_superset (s.op.mem_nhds w573381) w302158) i, v345744])
    refine ⟨_, fun v w573381 => ⟨w714672 v w573381, fun h => ?_, (w072722 v w573381).2⟩, fun v w573381 q => ?_⟩
    · rw [mul_sub, w785537 m.c m.w253539 (r := γ.1.map Int.cast) (by ext i j; simp [w964983.v930430]) (w954675.w825663 w617143.2 u) (w072722 v w573381).1 h, mul_one,
        sub_add_cancel]
    · rw [w131897, δ v w573381 (cG.w293545 w573381) (cG.w293545 (w714672 v w573381)) (mem_of_superset (s.op.mem_nhds w573381) fun w hw => (w072722 w hw).2.1) q]
      exact w433438 (w072722 v w573381).2.2.1 _
  have Y : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
  have nm := v952775 hb
  have poly : ∀ F, w056596 s 0 (300 * s.b) F → (∀ γ ∈ D.w499190 M, ∀ v ∈ s.U, F (K.cd (v089970 γ (K.pt v))) = F v) →
      ∃ Q : MvPolynomial (Fin (r + 1)) ℂ, Q.totalDegree ≤ A 1 b ∧
        ∀ y ∈ {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}, F (K.cd y) = eval (w603763 K (k + 1) θ J y) Q := fun F c i => by
    obtain ⟨H, hH, q⟩ := c.2.1
    have q' : ∀ y ∈ D.X, v229546 K (k + 1) θ J y ≠ 0 → H (K.cd y) = F (K.cd y) * v229546 K (k + 1) θ J y ^ 2 ^ (300 * s.b) := fun y hy h => by
      rw [← q _ (w441057 y hy h), (sh _).1, (K.bij.2 y hy).2.1]
    generalize hc : 2 ^ (300 * s.b) = c at q'
    obtain ⟨Q, w413276, w565278⟩ := full (((k + 1) * (K.N + 1) + 1 + 1) * (c + 1)) (fun y => H (K.cd y) * v229546 K (k + 1) θ J y)
      ⟨w887782 ((h1 _).1 (mul_mem hH s.hh.1)) fun y hy => by rw [Pi.mul_apply, (sh _).1, (K.bij.2 y hy).2.1], fun γ g y hy => by
        obtain ⟨w630743, w367541, w030712⟩ := w426023 γ g y hy
        by_cases h : v229546 K (k + 1) θ J y = 0
        · simp only [w030712, h, mul_zero]
        · have := i γ g _ (w441057 y hy h)
          rw [(K.bij.2 y hy).2.1] at this
          show H _ * _ = _ * (H _ * _)
          rw [q' y hy h, q' _ w630743 (w030712 ▸ mul_ne_zero (pow_ne_zero _ w367541) h), this, w030712, ← mul_assoc (k + 1), pow_mul, w964983.v930430]; ring⟩
    refine ⟨rename Fin.succ Q * X 0 ^ (c + 1), (totalDegree_mul _ _).trans ((add_le_add ((totalDegree_rename_le _ _).trans
      w413276.totalDegree_le) (totalDegree_X_pow _ _).le).trans (le_trans ?_ nm)), fun y h => ?_⟩
    · have c1 : c + 1 ≤ 2 ^ (390 * b) := hc ▸ Nat.pow_lt_pow_right one_lt_two (by omega)
      have c2 : (k + 1) * (K.N + 1) + 1 + 1 + 1 ≤ 2 ^ (10 * b) := (w770535 (by omega) w091031 N).1.trans (Nat.pow_le_pow_right two_pos (by omega))
      rw [← Nat.succ_mul, show 400 * b = 10 * b + 390 * b by omega, pow_add]
      exact Nat.mul_le_mul c2 c1
    · obtain ⟨hy, n0, n1 : w696482 K θ J y ≠ 0⟩ := h
      have a := w565278 y hy
      have a' := hom w413276 (θ y (J 0)) fun i => θ y i / θ y (J 0)
      simp only [mul_div_cancel₀ _ n0] at a'
      rw [q' y hy (mul_ne_zero n0 (pow_ne_zero _ n1)), a', v229546, mul_assoc, ← pow_succ, pow_mul, pow_succ' (θ y (J 0)), mul_pow,
        mul_pow, mul_left_comm, mul_assoc, mul_right_inj' (pow_ne_zero _ n0)] at a
      rw [map_mul, eval_rename, map_pow, eval_X, w603763, Fin.cons_zero, div_pow, ← mul_div_assoc,
        eq_div_iff (pow_ne_zero _ (pow_ne_zero _ n1)), a, mul_comm]
      rfl
  have w779923 : ∀ F, w056596 s 0 (300 * s.b) F → ∀ y ∈ {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}, w240050.w608761 D (fun x => F (K.cd x)) y ∧
      ‖F (K.cd y)‖ ≤ w857491 (A 1 b) (‖y‖ + ‖w603763 K (k + 1) θ J y‖) := fun F c y h => by
    refine ⟨(w240050.w298079.w102694 K h.1).2 ((c.w464246 _ (w121314 y h)).congr ?_), (c.2.2 _ (sZ ▸ w121314 y h) _ (mem_closedBall_self (by simp))).trans ?_⟩
    · filter_upwards [K.op.1.mem_nhds (K.bij.2 y h.1).1] with w hw
      rw [(K.bij.1 w hw).2]
    · rw [(sh _).2, (K.bij.2 y h.1).2.1, ← pow_mul, ← pow_mul, ← pow_add]
      refine w600072 (by omega) (le_trans (by omega) ((Nat.lt_two_pow_self (n := 400 * b)).le.trans nm)) (le_trans ?_ nm) (by positivity)
      exact (Nat.mul_le_mul_right _ Y).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
  choose! z w456755 w322672 using mv
  choose Ω w242179 w623131 using fun q i j => poly _ (w752463 q i j) fun γ g v w573381 => congrFun (congrFun (w322672 γ g v w573381 q) i) j
  choose Γ w917323 w360639 using fun i j => poly _ (w752123 i j) fun γ g v w573381 => congrFun (congrFun (by
    obtain ⟨-, -, a, -, c⟩ := w456755 γ g v w573381
    rw [mul_assoc] at c
    simp only [a, transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (w825663 D.L ℂ), w433438 c] :
      (w123711 K (v594492 K θ J) e (K.cd (v089970 γ (K.pt v))))ᵀ * w825663 D.L ℂ * w123711 K (v594492 K θ J) e (K.cd (v089970 γ (K.pt v))) =
        (w123711 K (v594492 K θ J) e v)ᵀ * w825663 D.L ℂ * w123711 K (v594492 K θ J) e v) i) j
  let σ := (Fintype.equivFin (w779472 K.N ⊕ Fin D.n)).symm
  refine ⟨_, fun y => (w123711 K (v594492 K θ J) e (K.cd y)).submatrix id σ, fun y => (w487802 K (v594492 K θ J) e Ψ (K.cd y)).submatrix σ id,
    (v195999 K).submatrix σ σ, (v532899 K).submatrix σ id, ⟨?_, fun y h i j => ⟨(w779923 _ (cG i (σ j)) y h).1, (w779923 _ (w667526 (σ j) i) y h).1⟩⟩,
    fun γ g u y h => ?_, fun y h => ⟨?_, congrArg (·.submatrix σ id) (w568725 K), fun v => ?_, fun v => ?_⟩,
    ⟨fun l => of fun i j => ∑ q with (J q.succ).succ = l, Ω q (σ i) (σ j), fun l i j => totalDegree_finsetSum_le
      (s := Finset.univ.filter fun q : Fin K.N => (J q.succ).succ = l) (f := fun q => Ω q (σ i) (σ j)) fun q _ => w242179 _ _ _,
      fun β e1 e2 i j => ?_⟩, ⟨of fun i j => Γ (σ i) (σ j), fun i j => w917323 (σ i) (σ j), fun y h => Matrix.ext fun i j => w360639 (σ i) (σ j) y h⟩,
    fun y h i j => ⟨(w779923 _ (cG i (σ j)) y h).2, (w779923 _ (w667526 (σ j) i) y h).2⟩⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (Nat.add_le_add_left n _).trans ((w770535 (by omega) w091031 N).2.1.trans ((Nat.pow_le_pow_right two_pos (by omega)).trans nm))
  · obtain ⟨-, a1, a2, a3, -⟩ := w456755 γ g _ (w121314 y h)
    rw [(K.bij.2 y h.1).2.1, a1 u] at a2 a3
    exact ⟨congrArg (·.submatrix id σ) a2, congrArg (·.submatrix σ id) a3⟩
  · exact (submatrix_mul_equiv _ _ _ σ _).trans (v122109 K m (P _ (w121314 y h)))
  · beta_reduce
    rw [submatrix_mul_equiv]
    exact (w392085 K w109143 ch h.1 v).1.trans (v687841 K m (P _ (w121314 y h)) v).1
  · beta_reduce
    rw [submatrix_mul_equiv]
    refine ((w392085 K w109143 ch h.1 v).2.trans (v687841 K m (P _ (w121314 y h)) v).2).trans ⟨fun ⟨u, a⟩ => ⟨u ∘ σ, ?_⟩, fun ⟨u, a⟩ => ⟨u ∘ σ.symm, ?_⟩⟩
    · rw [submatrix_mulVec_equiv, Function.comp_assoc u, σ.self_comp_symm]; exact a
    · rw [submatrix_mulVec_equiv] at a; exact a
  · have h := e1.self_of_nhds
    have w573381 := w121314 _ h
    have w269440 := (w482450 K (e1.mono fun _ => And.left) e2).hasDerivAt
    generalize deriv (fun u => K.cd (β u)) 0 = d at w269440
    have dt : ∀ q : Fin K.N, deriv (fun u => w603763 K (k + 1) θ J (β u) (J q.succ).succ) 0 = (v511422 (v594492 K θ J) (K.cd (β 0)) *ᵥ d) q :=
      fun q => by
        rw [← w129407, ← (((ht q).w464246 _ w573381).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 w269440).deriv]
        refine EventuallyEq.deriv_eq (e1.mono fun u hu => ?_)
        show _ = v594492 K θ J q (K.cd (β u))
        rw [v594492, (K.bij.2 _ hu.1).2.1]; rfl
    have w942729 : (∑ l, deriv (fun u => w603763 K (k + 1) θ J (β u) l) 0 • (of fun i j => ∑ q with (J q.succ).succ = l,
        Ω q (σ i) (σ j)).map (eval (w603763 K (k + 1) θ J (β 0)))) =
        (w487802 K (v594492 K θ J) e Ψ (K.cd (β 0)) * w069117 (w123711 K (v594492 K θ J) e) (K.cd (β 0)) d).submatrix σ σ := by
      have w396367 : w069117 (w123711 K (v594492 K θ J) e) (K.cd (β 0)) d = ∑ q, (v511422 (v594492 K θ J) (K.cd (β 0)) *ᵥ d) q •
          w069117 (w123711 K (v594492 K θ J) e) (K.cd (β 0)) ((v511422 (v594492 K θ J) (K.cd (β 0)))⁻¹ᵀ q) := by
        ext i j
        conv_lhs => rw [← one_mulVec d, ← nonsing_inv_mul _ (nz _ w573381).isUnit, ← mulVec_mulVec, mulVec_eq_sum]
        simp only [w069117, of_apply, map_sum, Matrix.sum_apply, op_smul_eq_smul, map_smul, Matrix.smul_apply]
      ext i j
      rw [w396367, Matrix.mul_sum, submatrix_apply, Matrix.sum_apply, Matrix.sum_apply,
        ← Finset.sum_fiberwise Finset.univ fun q : Fin K.N => (J q.succ).succ]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.smul_apply, map_apply, of_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [← (Finset.mem_filter.1 hq).2, dt, ← w623131 q _ _ _ h, Matrix.mul_smul]; rfl
    refine ((cG.w293545 w573381 i (σ j)).hasFDerivAt.comp_hasDerivAt 0 w269440).deriv.trans (Eq.symm ?_)
    refine (congrArg (fun X : w892880 _ => ((w123711 K (v594492 K θ J) e (K.cd (β 0))).submatrix id σ * X : w290106 _ _) i j) w942729).trans ?_
    beta_reduce
    rw [submatrix_mul_equiv, w433438 (show w123711 K _ e _ * w487802 K _ e Ψ _ = 1 from v122109 K m (P _ w573381)), Matrix.one_mul]; rfl

end w399838.v999912.w387038

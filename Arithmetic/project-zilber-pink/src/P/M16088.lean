import P.M45729
import P.M57786
import P.M80521
import P.M06464

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w399838.Z.w729266
open Matrix Complex MvPolynomial Filter Topology Metric w581521 w581521.H w581521.Z w581521.Z.w601201
open w581521.w964983 (w379299 v376252 w731612)
open w581521.v783488 (w122178)
section
variable {N d d' : ℕ} {f g : (Fin N → ℂ) → ℂ} {κ : Type} [Fintype κ] [DecidableEq κ] {M M' : (Fin N → ℂ) → Matrix κ κ ℂ}
def w544874 (d : ℕ) (f : (Fin N → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial (Fin N) ℂ, P.totalDegree ≤ d ∧ ∀ v, f v = eval v P
theorem w544874.const (a : ℂ) : w544874 (N := N) d fun _ => a := ⟨C a, (totalDegree_C a).trans_le d.zero_le, fun _ => (eval_C _).symm⟩
theorem w544874.v910903 (j : Fin N) : w544874 1 fun v => v j := ⟨X j, (totalDegree_X j).le, fun _ => (eval_X _).symm⟩
theorem w544874.mono (h : w544874 d f) (l : d ≤ d') : w544874 d' f := h.imp fun _ a => ⟨a.1.trans l, a.2⟩
theorem w544874.add : w544874 d f → w544874 d g → w544874 d fun v => f v + g v := fun ⟨P, a, b⟩ ⟨Q, a', b'⟩ =>
  ⟨P + Q, (totalDegree_add _ _).trans (max_le a a'), fun v => by rw [map_add, ← b, ← b']⟩
theorem w544874.mul : w544874 d f → w544874 d' g → w544874 (d + d') fun v => f v * g v := fun ⟨P, a, b⟩ ⟨Q, a', b'⟩ =>
  ⟨P * Q, (totalDegree_mul _ _).trans (add_le_add a a'), fun v => by rw [map_mul, ← b, ← b']⟩
theorem w544874.v078602 {ι : Type} (T : Finset ι) {f : ι → (Fin N → ℂ) → ℂ} (h : ∀ j, w544874 d (f j)) : w544874 d fun v => ∑ j ∈ T, f j v := by
  induction T using Finset.cons_induction with
  | empty => exact .const 0
  | cons a T n ih => simpa only [Finset.sum_cons] using (h a).add ih
theorem w544874.v227210 {ι : Type} (T : Finset ι) {f : ι → (Fin N → ℂ) → ℂ} (h : ∀ j, w544874 d (f j)) :
    w544874 (T.card * d) fun v => ∏ j ∈ T, f j v := by
  induction T using Finset.cons_induction with
  | empty => exact .const 1
  | cons a T n ih => simpa only [Finset.prod_cons, Finset.card_cons, add_one_mul, add_comm] using (h a).mul ih
def w558391 (d : ℕ) (M : (Fin N → ℂ) → Matrix κ κ ℂ) : Prop := ∀ i j, w544874 d fun v => M v i j
omit [Fintype κ] [DecidableEq κ] in
theorem w558391.const (a : Matrix κ κ ℂ) : w558391 (N := N) d fun _ => a := fun _ _ => .const _
omit [Fintype κ] [DecidableEq κ] in
theorem w558391.add (h : w558391 d M) (h' : w558391 d M') : w558391 d fun v => M v + M' v := fun i j => (h i j).add (h' i j)
omit [DecidableEq κ] in
theorem w558391.mul (h : w558391 d M) (h' : w558391 d' M') : w558391 (d + d') fun v => M v * M' v := fun i j => .v078602 _ fun k => (h i k).mul (h' k j)
theorem w558391.det (h : w558391 d M) : w544874 (Fintype.card κ * d) fun v => (M v).det := by
  simp only [det_apply']
  exact .v078602 _ fun σ => ((w544874.const (d := 0) _).mul (.v227210 _ fun k => h (σ k) k)).mono (zero_add _).le
theorem w544874.v509008 (h : w544874 d f) {W : Type} (c : W → Fin N → ℂ) :
    f ∘ c ∈ Submodule.span ℂ (Set.range fun (μ : Fin N → Fin (d + 1)) x => ∏ j, c x j ^ (μ j : ℕ)) := by
  obtain ⟨P, a, b⟩ := h
  rw [show f ∘ c = ∑ m ∈ P.support, P.coeff m • fun x => ∏ j, c x j ^ m j from funext fun x =>
    (b _).trans ((eval_eq' _ _).trans (by rw [Finset.sum_apply]; rfl))]
  exact Submodule.sum_mem _ fun m e => Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun j => ⟨m j, Nat.lt_succ_of_le
    (((monomial_le_degreeOf j e).trans (degreeOf_le_totalDegree P j)).trans a)⟩, rfl⟩)
theorem v728609 {W : Type} (c : W → Fin N → ℂ) {ρ : ℕ} {f : Fin ρ → W → ℂ} (l : LinearIndependent ℂ f)
    (h : ∀ a, ∃ g, w544874 d g ∧ f a = g ∘ c) : ρ ≤ (d + 1) ^ N := by
  classical
  have := linearIndependent_le_span' _ l _ (Set.range_subset_iff.2 fun a => let ⟨_, p, e⟩ := h a; e ▸ p.v509008 c)
  rw [Cardinal.mk_fin, Nat.cast_le] at this
  exact this.trans ((Fintype.card_range_le _).trans_eq (by simp))
theorem w704225 {a x : ℕ} (h : a ≤ 2 ^ (2 * (x + 2) ^ 2)) : a ≤ ack 6 x := by
  have k : 2 * (x + 2) ^ 2 + 2 ≤ 2 ^ (x + 1 + 3) := by
    clear h
    induction x with
    | zero => norm_num
    | succ x ih => rw [show 2 ^ (x + 1 + 1 + 3) = 2 ^ (x + 1 + 3) * 2 from pow_succ _ _]; generalize 2 ^ (x + 1 + 3) = y at ih; nlinarith [Nat.zero_le (x * x)]
  refine (((ack_ack_lt_ack_max_add_two 3 3 (x + 1)).le.trans (ack_succ_right_le_ack_succ_left 5 x)).trans' ?_)
  have := Nat.pow_le_pow_right two_pos k
  have p : 0 < 2 ^ (2 * (x + 2) ^ 2) := by positivity
  have q : 0 < (x + 2) ^ 2 := by positivity
  rw [pow_add] at this
  rw [ack_three, ack_three, Nat.sub_add_cancel (by omega)]
  omega
end

theorem w880545 {D : w063846} (c : w122178 D) : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
theorem w661354 {D : w063846} (c : w122178 D) (g : w427199 D.n ℂ) : ∃ f, w544874 (D.n * 2) f ∧ ∀ y ∈ D.X, D.w825404 g y = f (c.cd y) := by
  have a : w558391 1 fun v => ad D.L ℂ (c.B *ᵥ v) := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec, dotProduct]
    exact .v078602 _ fun k => w544874.mul (d := 1) (d' := 0) (.v078602 _ fun l => w544874.mul (d := 0) (d' := 1) (.const _) (.v910903 l)) (.const _)
  have b : w558391 2 fun v => D.e2 (c.B *ᵥ v) := ((w558391.const 1).add fun i j => (a i j).mono one_le_two).add fun i j => by
    simp only [sq]
    exact w544874.mul (d := 0) (d' := 2) (.const _) (a.mul a i j)
  exact ⟨_, ((((w558391.const (d := 0) (D.v132842 D.y₀ * g)).mul b).mul (w558391.const (d := 0) (D.v132842 D.y₀))).add
    (.const (1 - D.v132842 D.y₀))).det.mono (by rw [Fintype.card_fin]), fun y hy => by rw [(c.bij.2 y hy).2.2]; rfl⟩
theorem v469795 {D : w063846} (c : w122178 D) {W : Set (w295602 D.n ℝ)} (h : W ⊆ D.X) {ρ : ℕ} {g : Fin ρ → w427199 D.n ℂ}
    (i : ∀ b : Fin ρ → ℂ, (∀ x ∈ W, ∑ a, b a * D.w825404 (g a) x = 0) → b = 0) : ρ ≤ A 1 D.n := by
  have l : LinearIndependent ℂ fun a (x : W) => D.w825404 (g a) x := Fintype.linearIndependent_iff.2 fun b z =>
    congrFun (i b fun x m => (Finset.sum_apply (⟨x, m⟩ : W) _ fun a => b a • fun x : W => D.w825404 (g a) x).symm.trans (congrFun z _))
  have n := w880545 c
  refine w704225 ((v728609 (fun x : W => c.cd x) l fun a => (w661354 c (g a)).imp fun f p =>
    ⟨p.1, funext fun x => p.2 x (h x.2)⟩).trans ?_)
  exact (Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) _).trans
    ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right two_pos (by nlinarith)))
theorem w012631 (N i : ℕ) : ∀ b, v452230 N i b ≤ 4 ^ i * (N + i + b + 2) := by
  induction i with
  | zero => exact fun b => by rw [v452230]; omega
  | succ i ih =>
    intro b
    have := ih (2 * b + 2)
    have := Nat.le_mul_of_pos_left (N + i + b) (Nat.pow_pos (n := i) four_pos)
    rw [v452230, pow_succ]
    generalize 4 ^ i = y at *
    nlinarith [Nat.zero_le (y * N), Nat.zero_le (y * i), Nat.zero_le (y * b)]
theorem w263311 (i N : ℕ) : ∃ c ≤ 4 ^ i * (N + i + 1 + 2), ∀ s (A : w779472 s → Fin s → w779472 s) p (z : w779472 s → w779472 N) (r B x : ℝ),
    AnalyticAt ℂ A p → AnalyticAt ℂ z p → 0 < r → r ≤ 1 → 1 ≤ B → 1 ≤ x → ∀ F : w779472 N → ℂ, AnalyticOnNhd ℂ F (ball (z p) r) →
      (∀ v ∈ ball (z p) r, ‖F v‖ ≤ B) → (∀ j, v579169 A i (fun w => z w j - z p j) p x) →
        v579169 A i (fun w => F (z w)) p ((2 * B * x / r) ^ c) := ⟨_, w012631 N i 1, fun s A p z r B x hA hz w575353 r1 w971503 x1 => by
  have e : r * (2 * B * x / r) ^ 1 = 2 * B * x := by rw [pow_one, mul_div_cancel₀ _ w575353.ne']
  have l : 2 * B * x ≤ (2 * B * x / r) ^ 1 := (le_div_self (by positivity) w575353 r1).trans_eq (pow_one _).symm
  have hK : 2 ≤ 2 * B * x / r := le_trans (by nlinarith) (l.trans_eq (pow_one _))
  have a1 := e.ge.trans' (show 1 ≤ _ by nlinarith)
  have a2 := l.trans' (show B ≤ _ by nlinarith)
  have a3 := l.trans' (show x ≤ _ by nlinarith)
  exact fun F a b c => (v527400 hK hA hz w575353 a1 a (fun v m => (b v m).trans a2) fun j => ⟨(analyticAt_pi_iff.1 hz j).sub
    analyticAt_const, fun l e => (c j l e).trans a3⟩).2⟩
theorem w236842 {N n s i c : ℕ} (h : N ≤ n) (l : c ≤ 4 ^ i * (N + i + 1 + 2)) : c * Fintype.card (v327689 s i) * 2 ≤ A 2 (s + i + n) := by
  refine (w704225 ?_).trans (lt_ack_right 6 _).le
  have k : Fintype.card (v327689 s i) ≤ (i + 1) ^ s := (Fintype.card_subtype_le _).trans_eq (by simp)
  calc _ ≤ (2 ^ 2) ^ i * 2 ^ (N + i + 1 + 2) * (2 ^ i) ^ s * 2 ^ 1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (l.trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le))
        (k.trans (Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) _)))
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by nlinarith)
theorem move {D : w063846} {U y₁ y₂} (h : D.w496948 U y₁) (m : y₂ ∈ D.v460018 U y₁) : D.w496948 U y₂ ∧ D.v460018 U y₁ = D.v460018 U y₂ :=
  ⟨⟨m.1, h.2.1, fun x e => by
    rw [← sub_add_cancel y₂ y₁, L.w512220, add_mulVec]
    exact add_mem (L.w383338 h.2.1 _ m.2 _ (L.w663332 e)) (h.2.2 x e)⟩, Set.ext fun y => and_congr_right fun _ => by
      rw [← sub_add_sub_cancel y y₂ y₁]; exact (w398963 U).add_mem_iff_left m.2⟩

set_option maxHeartbeats 400000 in
theorem w439663 (cn : w731612) : w216079 := fun D c U y₀ hU₀ => by
  obtain ⟨d, Q, hQ⟩ := w637437 c
  obtain ⟨ρ, g, g1, g2⟩ := w910911 c (W := D.v460018 U y₀) fun _ => And.left
  refine ⟨ρ, v469795 c (fun _ => And.left) g1, g, g1, fun y₁ m₁ s i ρ' σ P => ?_⟩
  obtain ⟨hU, w094317⟩ := move hU₀ m₁
  rw [w094317] at g1 g2 ⊢
  have w499379 := w384949.w628987
  obtain ⟨c1, -, -, -, _, _, c2, -⟩ := cn D
  obtain ⟨n, hn, w555825⟩ := w263311 i c.N
  have pa : ∀ (P : v288669 c.N) v, AnalyticAt ℂ (eval · P) v := fun P v => AnalyticOnNhd.eval_mvPolynomial P v trivial
  obtain ⟨r, w575353, r1, hr⟩ : ∃ r > 0, r ≤ 1 ∧ ball (c.cd y₁) r ⊆ c.Ω := by
    obtain ⟨r, a, b⟩ := isOpen_iff.1 c.op.1 _ (c.bij.2 _ hU.1).1
    exact ⟨min r 1, lt_min a one_pos, min_le_right _ _, (ball_subset_ball (min_le_left _ _)).trans b⟩
  obtain ⟨B, w971503, hB⟩ : ∃ B ≥ 1, ∀ v ∈ c.Ω, ∀ j, ‖eval v (Sum.elim (fun a => Q (g a)) P j)‖ ≤ B := by
    obtain ⟨B, h⟩ := c.op.2.2.1.isCompact_closure.exists_bound_of_continuousOn
      (continuousOn_pi.2 fun j v _ => (pa (Sum.elim (fun a => Q (g a)) P j) v).continuousAt.continuousWithinAt)
    exact ⟨max B 1, le_max_right _ _, fun v m j => le_max_of_le_left ((norm_le_pi_norm _ j).trans (h v (subset_closure m)))⟩
  have w643057 : B ≤ 2 ^ d * B := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
  have hb := w236842 (w880545 c) hn (s := s)
  generalize hk : Fintype.card (v327689 s i) = k at hb
  refine ⟨(k.factorial * (2 * (2 ^ d * B) / r) ^ (n * k)) ^ 2 / v376252 D y₁ ^ ρ, n * k * 2, hb, fun y hy => ?_⟩
  obtain ⟨t, w425014, tt, rfl, w731930⟩ := w384949.mid D U y₁ hU y hy
  refine ⟨t, w425014, tt, rfl, fun z w A x hz hA e ev x1 hj => ?_⟩
  have t2 : ∀ x, t *ᵥ t *ᵥ x = x := fun x => by rw [mulVec_mulVec, tt, one_mulVec]
  have co := fun x hx => c1 _ (w384949.w731153 w425014.1) x hx _ (w384949.w104969 w425014 hx)
  choose M hM using fun a => g2 (g a * t.map ofReal)
  have M2 : of M * of M = 1 := Matrix.ext fun a => congrFun (sub_eq_zero.1 (g1 ((of M * of M) a - (1 : w427199 ρ ℂ) a) fun x hx => by
    have := (co x hx.1).2.1 (g a * t.map ofReal)
    rw [mul_assoc, w384949.w310978 tt, mul_one, hM a _ (w731930 x hx), Finset.sum_mul] at this
    simp only [mul_assoc, ← (co x hx.1).2.1, hM _ x hx, Finset.mul_sum] at this
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.mul_apply, of_apply, Finset.sum_mul, mul_assoc, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact sub_eq_zero.2 (Finset.sum_comm.trans this.symm)))
  have w064955 : ‖(of M).det‖ ^ 2 = 1 := by rw [sq, ← norm_mul, ← det_mul, M2, det_one, norm_one]
  obtain ⟨w271445, -, w630743⟩ := co y₁ hU.1
  rw [show (t.map ofReal).map star = t.map ofReal from Matrix.ext fun _ _ => conj_ofReal _, mul_assoc,
    inv_eq_right_inv (w384949.w310978 tt), w384949.w310978 tt, mul_one] at w630743
  have w873201 : ρ ≠ 0 := by
    rintro rfl
    exact (g2 _).elim fun b h => w271445 (h y₁ ⟨hU.1, by simp⟩)
  have w934220 := e ▸ (c.bij.2 _ hy.1).1
  have w573381 := (w499379 D c t w425014 _ w934220).1.fun_comp hz
  have v0 : c.cd (t *ᵥ c.pt (z w)) = c.cd y₁ := by rw [e, (c.bij.2 _ hy.1).2.1, t2]
  have w037919 := hz.continuousAt.eventually (c.op.1.mem_nhds w934220)
  have q0 := (hQ (t.map ofReal)).2
  generalize hκ : D.w825404 (t.map ofReal) y₁ = κ at w271445 w630743
  obtain ⟨G, w979360, G2⟩ : ∃ G : Fin ρ ⊕ Fin ρ' → w779472 c.N → ℂ, (∀ a, G (.inl a) = (eval · (Q (g a)))) ∧ ∀ b, G (.inr b) = fun v =>
    eval v (Q (t.map ofReal)) / κ * eval (c.cd (t *ᵥ c.pt v)) (P b) := ⟨Sum.elim _ _, fun _ => rfl, fun _ => rfl⟩
  have w950745 : ∀ j, ∀ v ∈ ball (c.cd y₁) r, AnalyticAt ℂ (G j) v ∧ ‖G j v‖ ≤ 2 ^ d * B := by
    rintro (a | b) v m
    · exact w979360 a ▸ ⟨pa _ _, (hB v (hr m) (.inl a)).trans w643057⟩
    rw [G2]
    refine ⟨(pa _ _).div_const.fun_mul ((pa _ _).fun_comp (w499379 D c t w425014 v (hr m)).1), norm_mul_le_of_le ?_
      (hB _ (c.bij.2 _ (w425014.2 _ (c.bij.1 v (hr m)).1)).1 (.inr b))⟩
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 w271445), ← hκ, q0 _ hU.1]
    exact v456095 (hQ _).1 (fun u m => by
      rw [← (c.bij.1 u (hr m)).2, ← q0 _ (c.bij.1 u (hr m)).1]; exact (co _ (c.bij.1 u (hr m)).1).1) m
  rw [← v0] at w950745 hj
  have := w171733 (h := fun w' => eval (c.cd (t *ᵥ c.pt (z w'))) (Q (t.map ofReal)) / κ) (f := w581994 c g P σ z)
    (g := fun μ w' => G (σ μ) (c.cd (t *ᵥ c.pt (z w')))) (M := (fromBlocks (κ⁻¹ • (of M)ᵀ) 0 0 1).submatrix σ σ) hA
    ((pa _ _).fun_comp w573381).div_const (by rw [v0, ← q0 _ hU.1, hκ, div_self w271445]) (fun μ => by
      rw [w581994]
      rcases σ μ with a | b
      · exact ((pa (Q (g a)) _).fun_comp hz).congr (w037919.mono fun u m => by
          rw [Sum.elim_inl, (hQ _).2 _ (c.bij.1 _ m).1, (c.bij.1 _ m).2])
      · exact (pa _ _).fun_comp hz) (fun μ => ((w950745 (σ μ) _ (mem_ball_self w575353)).1.comp_of_eq w573381 rfl :)) ((ev.and w037919).mono fun u m μ => by
      have a1 := w731930 _ m.1
      refine .trans ?_ (σ.sum_comp fun l => fromBlocks (κ⁻¹ • (of M)ᵀ) 0 0 1 l (σ μ) * G l (c.cd (t *ᵥ c.pt (z u)))).symm
      rw [w581994, Fintype.sum_sum_type]
      simp only [w979360, G2, (c.bij.2 _ a1.1).2.1, t2, (c.bij.1 _ m.2).2, ← (hQ _).2 _ a1.1]
      rcases σ μ with a | b
      · have := ((co _ a1.1).2.1 (g a)).symm.trans (hM a _ a1)
        rw [t2] at this
        simp [mul_assoc, ← Finset.mul_sum, ← this]
        ring
      · simp [Matrix.one_apply]) fun μ => (w555825 s A w _ r _ x hA w573381 w575353 r1 (w643057.trans' w971503) x1) _ (fun v m => (w950745 _ v m).1)
        (fun v m => (w950745 _ v m).2) hj
  rw [hk, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one, det_smul, det_transpose, Fintype.card_fin, norm_mul,
    norm_pow, norm_inv, ← pow_mul] at this
  exact fin (norm_nonneg _) this w064955 w630743 (c2 _ hy.1).1 (c2 _ hy.1).2.1 (norm_pos_iff.2 w271445) w873201

end w399838.Z.w729266

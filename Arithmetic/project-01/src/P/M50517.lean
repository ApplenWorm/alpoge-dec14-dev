import P.M36407
set_option autoImplicit false

namespace w740347.w230289
open MvPolynomial Filter w955610 E291425 Matrix Topology
open scoped ENNReal
noncomputable section

theorem v469795 {Q ι : Type} [Field Q] [Finite ι] (I : Ideal (MvPolynomial ι Q)) (e : ℕ) : ∃ (N : ℕ) (m : Fin N → MvPolynomial ι Q),
    (∀ l, (m l).IsHomogeneous e) ∧ (∀ a : Fin N → Q, ∑ l, C (a l) * m l ∈ I → a = 0) ∧
      ∀ G : MvPolynomial ι Q, G.IsHomogeneous e → ∃ a : Fin N → Q, ∑ l, C (a l) * m l - G ∈ I := by
  have : FiniteDimensional Q (homogeneousSubmodule ι Q e) := Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree ι Q e)
    fun G h => (mem_restrictTotalDegree _ _ _).2 (IsHomogeneous.totalDegree_le h)
  let B := Module.finBasis Q ((homogeneousSubmodule ι Q e).map (Ideal.Quotient.mkₐ Q I).toLinearMap)
  choose m h1 h2 using fun l => (B l).2
  have k : ∀ a : Fin _ → Q, (∑ l, a l • B l).1 = Ideal.Quotient.mkₐ Q I (∑ l, C (a l) * m l) := fun a => by
    simp only [Submodule.coe_sum, Submodule.coe_smul, ← h2, C_mul', map_sum, map_smul, AlgHom.toLinearMap_apply]
  exact ⟨_, m, h1, fun a q => _root_.funext (Fintype.linearIndependent_iff.1 B.linearIndependent a (Subtype.ext
    ((k a).trans (Ideal.Quotient.eq_zero_iff_mem.2 q)))), fun G h => ⟨_, Ideal.Quotient.eq.1 ((k _).symm.trans
      (congrArg Subtype.val (B.sum_repr ⟨_, G, h, rfl⟩)))⟩⟩
variable {σ : w816080} {D : w161820 σ} (A : v393366 D.J) (a : Fin 2)
abbrev w300491 (D : w161820 σ) := Fin (D.M + 1) → σ.Q
def ψ (z : w300491 D) (k : Fin (A.r a)) : σ.Q := aeval z (A.P a k)
def v099498 (y : ℕ → w300491 D) : Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q := of fun l => ψ A a (y (l + 1))
def w269440 (y : ℕ → w300491 D) (i : Fin (A.r a)) (z : w300491 D) : σ.Q := ((v099498 A a y).updateRow i (ψ A a z)).det
def v054026 (y : ℕ → w300491 D) (i j : Fin (A.r a)) (z : w300491 D) : Fin 2 → σ.Q := ![w269440 A a y i z * w269440 A a y j (y 0), w269440 A a y i (y 0) * w269440 A a y j z]
theorem w867374 (y : ℕ → w300491 D) (i) (c : σ.Q) (z : w300491 D) : w269440 A a y i (c • z) = c ^ (A.e + 1 + a) * w269440 A a y i z := by
  rw [w269440, show ψ A a (c • z) = c ^ (A.e + 1 + a) • ψ A a z from _root_.funext fun k => w387345 (A.hom a k) c z, det_updateRow_smul, w269440]
theorem w870435 (y : ℕ → w300491 D) (i : Fin (A.r a)) (n : ℕ) :
    (of fun k : Fin (A.r a) => ψ A a (y (if k = i then n else k.1 + 1))).det = w269440 A a y i (y n) :=
  congrArg det (Matrix.ext fun k l => by by_cases e : k = i <;> simp [v099498, updateRow_apply, e])
theorem w432719 (y : ℕ → w300491 D) (z : w300491 D) : (diagonal (fun i => (w269440 A a y i (y 0))⁻¹) * (v099498 A a y)ᵀ.adjugate) *ᵥ ψ A a z =
    fun i => (w269440 A a y i (y 0))⁻¹ * w269440 A a y i z := by
  rw [← mulVec_mulVec, ← cramer_eq_adjugate_mulVec]
  funext i
  rw [mulVec_diagonal, cramer_transpose_apply]
  rfl
theorem w312765 {v : Fin 2 → σ.Q} (h : ∀ t : ℕ, ∀ᶠ s in σ.U, v818239 (fun k => σ.rep (v k) s) ≤ 1 / ((t : ℝ) + 1) * σ.J s) : σ.w868153 v = 0 := by
  refine le_zero_iff.1 (ENNReal.le_of_forall_pos_le_add fun ε e _ => ?_)
  obtain ⟨t, u⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε from e)
  rw [w816080.w868153]
  simpa [w816080.w625267] using σ.v277031 (p := 1) (g := σ.J) (C := 0) zero_le_one ε.coe_nonneg
    (((h t).and (σ.w578772.eventually_ge_atTop 0)).mono fun s v =>
      (one_mul _).trans_le (v.1.trans ((mul_le_mul_of_nonneg_right u.le v.2).trans_eq (add_zero _).symm)))
theorem w432144 {u v u' v' : σ.Q} (p : u ≠ 0) (q : v ≠ 0) (h : σ.w868153 ![u' * v, u * v'] = 0) : σ.w868153 ![u⁻¹ * u', v⁻¹ * v'] = 0 := by
  rw [← σ.w056427 _ (mul_ne_zero p q), ← h]
  congr 1
  funext l
  fin_cases l <;> simp <;> field_simp
section
variable {T : Type} {y : (T → σ.Q) → ℕ → w300491 D} {z : (T → σ.Q) → w300491 D}
theorem w715155 (h : ∀ j, (fun x => z x j) ∈ w862040 σ T) (k) : (fun x => ψ A a (z x) k) ∈ w862040 σ T := by
  simpa only [ψ, aeval_map_algebraMap] using w142876 h (map (algebraMap D.E σ.Q) (A.P a k))
theorem w832330 (hy : ∀ n j, (fun x => y x n j) ∈ w862040 σ T) (h : ∀ j, (fun x => z x j) ∈ w862040 σ T) (i) :
    (fun x => w269440 A a (y x) i (z x)) ∈ w862040 σ T := w101467 fun l k => by
  simp only [updateRow_apply]
  split_ifs
  exacts [w715155 A a h k, w715155 A a (hy _) k]
end
variable {K : ℕ → IntermediateField D.E σ.Q} (w097175 : Monotone K) {y : ℕ → ℕ → w300491 D}
  (h : ∀ l n, w588642 D.I K 0 (Nat.pair l n) (y l n) ∧ y l n ∈ D.P)
include w097175 h
theorem w783438 (l : ℕ) {ν : Fin (A.r a) → ℕ} (i : Function.Injective ν) : (of fun k => ψ A a (y l (ν k))).det ≠ 0 := by
  have := w325159 (P := fun k => map (algebraMap D.E σ.Q) (A.P a k)) (τ := fun k => Nat.pair l (ν k)) w097175
    (fun _ _ e => i (Nat.pair_eq_pair.1 e).2) (fun k => (h l (ν k)).1)
    (fun k => ⟨w640019.2 fun α => by rw [coeff_map]; exact (K 0).algebraMap_mem _, (A.hom a k).map _⟩) fun c q => _root_.funext fun k =>
      (Module.forall_dual_apply_eq_zero_iff D.E _).1 fun φ => Fintype.linearIndependent_iff.1 (A.ind a) (fun k => φ (c k))
        (((map_sum (Ideal.Quotient.mkₐ D.E D.J).toLinearMap _ _).trans (Finset.sum_congr rfl fun k _ =>
          (Ideal.Quotient.mkₐ D.E D.J).toLinearMap.map_smul (φ (c k)) (A.P a k))).symm.trans
          (Ideal.Quotient.eq_zero_iff_mem.2 (v467982 (D.w309973.2.ge q) φ))) k
  simp only [aeval_map_algebraMap] at this
  exact this
theorem w841969 (l : ℕ) (i) {n : ℕ} (q : n = 0 ∨ A.r a < n) : w269440 A a (y l) i (y l n) ≠ 0 :=
  (w870435 A a (y l) i n).symm.trans_ne <| w783438 A a w097175 h l fun k k' e => by
    have := k.2
    have := k'.2
    by_cases u : k = i <;> by_cases v : k' = i <;> simp only [u, v, ite_true, ite_false] at e ⊢ <;> omega
theorem v777704 {m : ℕ} (ν : Fin m → ℕ) : v658437 D.J D.κ fun l : Fin m => y l (ν l) := by
  have := D.prime
  obtain ⟨f, b⟩ := v720612 D.dim D.hom (h 0 0).1.2.1 (h 0 0).1.2.2.1
  exact ⟨fun l => ⟨fun P q => (aeval_map_algebraMap σ.Q _ _).symm.trans ((h l (ν l)).1.2.1 _ q), 0, (h l (ν l)).1.2.2.1⟩,
    w774648 (τ := fun l : Fin m => Nat.pair l (ν l)) w097175 (fun _ _ e => Fin.ext (Nat.pair_eq_pair.1 e).1) (fun l => (h l (ν l)).1) D.dim D.hom D.w309973.2 b⟩
theorem v588094 (det : w222084) {C₀ : ℝ≥0∞} (c : C₀ ≠ ⊤) (p : ∀ m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q, C.det ≠ 0 ∧
    ∀ x : Fin m → w300491 D, (∀ i, x i ∈ D.P) → v658437 D.J D.κ x → σ.w868153 (C *ᵥ w401430 (A.P a) x) ≤ C₀) (i j) {n : ℕ} (q : A.r a < n) :
    Tendsto (fun l => σ.w868153 (v054026 A a (y l) i j (y l n))) atTop (𝓝 0) := by
  refine ENNReal.tendsto_atTop_zero_of_tsum_ne_top (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.natCast_ne_top (A.r a))) c) (ENNReal.tsum_le_of_sum_range_le (c := 2 * A.r a * C₀) fun m => ?_))
  obtain ⟨C, c0, p⟩ := p m
  let ν : Fin 2 × Fin (A.r a) → ℕ := fun t => if t = (0, i) then n else if t = (1, j) then 0 else t.2 + 1
  have e : ∀ k : Fin (A.r a), ν (0, k) = (if k = i then n else k.1 + 1) ∧ ν (1, k) = (if k = j then 0 else k.1 + 1) ∧
      ν (Equiv.swap (0, i) (1, j) (0, k)) = (if k = i then 0 else k.1 + 1) ∧
      ν (Equiv.swap (0, i) (1, j) (1, k)) = if k = j then n else k.1 + 1 := fun k =>
    ⟨by simp [ν], by simp [ν], by by_cases u : k = i <;> simp [ν, Equiv.swap_apply_def, u],
      by by_cases u : k = j <;> simp [ν, Equiv.swap_apply_def, u]⟩
  have := det σ _ m C (fun l t => ψ A a (y l (ν t))) (fun _ => Equiv.swap (0, i) (1, j)) C₀ c0 (fun l => by
    simp only [Fin.forall_fin_two, e, w870435]
    exact ⟨⟨w841969 A a w097175 h l i (.inr q), w841969 A a w097175 h l i (.inl rfl)⟩, w841969 A a w097175 h l j (.inl rfl), w841969 A a w097175 h l j (.inr q)⟩)
    fun t => p _ (fun l => (h l _).2) (v777704 w097175 h fun l => ν (t l))
  simp only [Fin.prod_univ_two, e, w870435] at this
  rwa [Finset.sum_range]
omit w097175 h

set_option maxHeartbeats 400000 in
theorem w118727 : w133676 := fun w457624 sat det w042049 σ D => by
  obtain ⟨A, C₀, c0, p⟩ := w042049 σ D
  choose N m m1 w066881 w894543 using v469795 D.I
  obtain ⟨K, z, w097175, w450000, h⟩ := v113546 (D := D) w457624 sat (Set.countable_range fun t : (Σ e, Fin (N e)) × (Fin (D.M + 1) →₀ ℕ) =>
    (m t.1.1 t.1.2).coeff t.2)
  let R := A.r 0 + A.r 1 + 1
  have hR : ∀ a n, A.r a < R + n := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  let g : Bool → w300491 D → w300491 D := fun b x => cond b (v987712 D.F x) x
  obtain ⟨x, q⟩ := w350603 sat (S := fun (t : ℕ × ℕ) (x : ℕ × Fin (D.M + 1) → σ.Q) => (x.curry (R + t.1) ∈ D.P ∧
      ¬ (of fun (l : Fin (N t.1)) k => aeval (x.curry (R + l)) (m t.1 k)).det = 0) ∧ ∀ a, ¬ (v099498 A a x.curry).det = 0 ∧ ∀ i,
        ¬ w269440 A a x.curry i (x.curry 0) = 0 ∧ ∀ b, ¬ w269440 A a x.curry i (g b (x.curry (R + t.1))) = 0 ∧ ∀ j, ∀ᶠ s in σ.U,
          v818239 (fun k => σ.rep (v054026 A a x.curry i j (g b (x.curry (R + t.1))) k) s) ≤ 1 / ((t.2 : ℝ) + 1) * σ.J s) (fun t => by
    have u : ∀ n j, (fun x : ℕ × Fin (D.M + 1) → σ.Q => x.curry n j) ∈ w862040 σ _ := fun n j => w811529 (n, j)
    have v : ∀ b j, (fun x : ℕ × Fin (D.M + 1) → σ.Q => g b (x.curry (R + t.1)) j) ∈ w862040 σ _ :=
      Bool.forall_bool.2 ⟨u _, fun j => w142876 (u _) _⟩
    exact ((w629840 D.tov930451 (u _)).v873474 (w012518 (w101467 fun l k => w142876 (u _) _)).v560486).v873474 (.all fun a =>
      (w012518 (w101467 fun l k => w715155 A a (u _) k)).v560486.v873474 (.all fun i => (w012518 (w832330 A a u (u 0) i)).v560486.v873474 (.all fun b =>
        (w012518 (w832330 A a u (v b) i)).v560486.v873474 (.all fun j => w430571 (Fin.forall_fin_two.2
          ⟨mul_mem (w832330 A a u (v b) i) (w832330 A a u (u 0) j), mul_mem (w832330 A a u (u 0) i) (w832330 A a u (v b) j)⟩)
            fun s w => v818239 w ≤ 1 / ((t.2 : ℝ) + 1) * σ.J s))))) fun s => by
    have h0 := fun l n => h (Nat.pair l n)
    refine (((eventually_all_finset s).2 fun t _ => ?_ : ∀ᶠ l in atTop, _).exists).elim fun l u =>
      ⟨Function.uncurry fun n => z (Nat.pair l n), u⟩
    simp only [Function.curry_uncurry]
    refine (Eventually.of_forall fun l => ⟨(h _).2, w325159 (τ := fun k : Fin (N t.1) => Nat.pair l (R + k)) w097175
      (fun _ _ e => Fin.ext (Nat.add_left_cancel (Nat.pair_eq_pair.1 e).2))
      (fun k => (h0 l (R + k)).1) (fun k => ⟨w640019.2 fun α => w450000 ⟨(⟨_, k⟩, α), rfl⟩, m1 _ k⟩) (w066881 _)⟩).and (eventually_all.2 fun a =>
        (Eventually.of_forall fun l => w783438 A a w097175 h0 l fun _ _ e => Fin.ext (Nat.succ_injective e)).and (eventually_all.2 fun i =>
          (Eventually.of_forall fun l => w841969 A a w097175 h0 l i (.inl rfl)).and (eventually_all.2 fun b => ?_)))
    choose c c1 c2 using show ∀ n, ∃ c : σ.Q, c ≠ 0 ∧ w588642 D.I K 0 n (c • g b (z n)) ∧ c • g b (z n) ∈ D.P from fun n => by
      cases b
      exacts [⟨1, one_ne_zero, by rw [one_smul]; exact h n⟩, v513559 w457624 (h n).1 (h n).2]
    let y : ℕ → ℕ → w300491 D := fun l n => if n = R + t.1 then c (Nat.pair l n) • g b (z (Nat.pair l n)) else z (Nat.pair l n)
    have hy : ∀ l n, w588642 D.I K 0 (Nat.pair l n) (y l n) ∧ y l n ∈ D.P := fun l n => by
      simp only [y]
      split_ifs
      exacts [c2 _, h _]
    have e1 : ∀ l, w269440 A a (y l) = w269440 A a fun n => z (Nat.pair l n) := fun l => funext₂ fun i w => by
      rw [w269440, w269440, show v099498 A a (y l) = _ from congrArg of (_root_.funext fun k => congrArg (ψ A a) (ite_eq_right (by
        have := hR a t.1
        have : A.r a + 1 ≤ R := by fin_cases a <;> simp [R] <;> omega
        omega))), v099498]
    have e2 : ∀ l, y l 0 = z (Nat.pair l 0) := fun l => ite_eq_right (by omega)
    have w694113 : ∀ l, y l (R + t.1) = _ := fun l => ite_eq_left rfl
    refine (Eventually.of_forall fun l => right_ne_zero_of_mul (by
      rw [← w867374, ← w694113, ← e1]; exact w841969 A a w097175 hy l i (.inr (hR a _)))).and (eventually_all.2 fun j =>
        ((v588094 A a w097175 hy det c0 (p a) i j (hR a t.1)).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 Nat.one_div_pos_of_nat))).mono
          fun l u => σ.v338749 (((σ.w056427 _ (pow_ne_zero (A.e + 1 + a) (c1 (Nat.pair l (R + t.1))))).symm.trans
            (congrArg σ.w868153 ?_)).trans_lt u))
    simp [v054026, e1, e2, w694113, w867374, mul_assoc, mul_left_comm]
  generalize x.curry = y at q
  refine ⟨A, fun a => diagonal (fun i => (w269440 A a y i (y 0))⁻¹) * (v099498 A a y)ᵀ.adjugate, Set.range fun n => y (R + n), fun a => ?_,
    fun G e u v => by_contra fun w => v ?_, ?_⟩
  · rw [det_mul, det_diagonal, det_adjugate, det_transpose]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (((q 0).2 a).2 i).1) (pow_ne_zero _ ((q 0).2 a).1)
  · obtain ⟨c, u⟩ := w894543 e G u
    obtain rfl := eq_zero_of_mulVec_eq_zero (v := c) (q (e, 0)).1.2 (_root_.funext fun l => by
      have : aeval (y (R + l)) _ = 0 := (q (l, 0)).1.1.2.1 u
      rw [map_sub, show aeval (y (R + l)) G = 0 from not_not.1 fun n => w ⟨_, ⟨l, rfl⟩, n⟩] at this
      simpa [mulVec, dotProduct, mul_comm] using this)
    simpa using u
  rintro _ ⟨n, rfl⟩
  refine ⟨(q (n, 0)).1.1, fun a w u => ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b, w = g b (y (R + n)) := u.elim (⟨false, ·⟩) (⟨true, ·⟩)
  have k := fun i => ((q (n, 0)).2 a).2 i
  exact (congrArg σ.w868153 (w432719 A a y _)).trans (w565763 (fun i => mul_ne_zero (inv_ne_zero (k i).1) ((k i).2 b).1) fun i j =>
    w432144 (k i).1 (k j).1 (w312765 fun t => ((((q (n, t)).2 a).2 i).2 b).2 j))
end
end w740347.w230289

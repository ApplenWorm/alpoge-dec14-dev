import P.M41164
import P.M38946

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 v767560
open w439130.w906888.w682013.w597945 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712 v405171)

namespace w638772
theorem w897586 {σ B : Type} [Fintype σ] [Fintype B] {top : B → σ}
    (inj : Function.Injective top) (o : σ → ℕ) :
    w684347 top o ≤ ∑ α, o α := by
  classical
  rw [w684347, Finset.card_filter]
  refine (Finset.sum_le_sum (g := fun β => o (top β)) fun β _ => by split_ifs <;> omega).trans ?_
  rw [← Finset.sum_image (s := Finset.univ) (g := top) (f := o) fun _ _ _ _ h => inj h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem w198258 (w072617 : w669826) (house : w246908) {A : v166225} {n : ℕ} {L : w140411 A n}
    (hN : L.v502187) {K k : ℕ}
    (un : w626514 L K k) {N : Fin (K + 2) → ℤ} {u : Fin (K + 2) → A.M.F}
    (C : A.w569116 (K + 2) L.ρ (K + 2) N u) {s : A.v129527}
    {q m : ℕ} (hq : 0 < q) (w255491 : Real.log q ≤ L.x) (hu : ∑ v, A.D (u v) ≤ k * L.top)
    (hs : w168457 s ≤ 2 * L.J)
    (ne : ∀ v, s ≠ N v * (q ^ m : ℕ)) (le : ∀ v, |((N v * (q ^ m : ℕ) : ℤ) : ℝ)| ≤
        Real.exp (2 * L.J)) :
    L.S.w953472 L.μ₁ fun P => ∃ t : v608917 P.1, IsUnit ((q ^ m : ℕ) : v608917 P.1) ∧
        (q ^ m : ℕ) * t = P.2 s ∧
      (∀ v, IsUnit (t - (N v : v608917 P.1))) ∧ dist (A.w420401 P (w029595 C s (q ^ m)))
        (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) (fun v => A.w420401 P (u v))
                 (w356867 t)) ≤ 1 := by
  have M := w072617 L.S
  have w585370 := un.range.2.2.2.1.trans un.range.2.2.2.2
  obtain ⟨f, g, below, sum, red⟩ := hN.w771921.1.red C
  have int := (house (0 : A.v129527) 0).2.2.2.2.2.2.1
  have units := M.all Finset.univ _ (fun (v : Fin (K + 2)) P =>
      IsUnit (P.2 (s - N v * (q ^ m : ℕ)))) fun v _ =>
    M.unit _ (5 * L.J) (sub_ne_zero.2 (ne v)) ((house _ 0).2.1.trans (by
      have a := (house s (-((N v : A.v129527) * (q ^ m : ℕ)))).2.2.2.1
      have b := int _ _ (by linarith) (le v)
      rw [Int.cast_mul, Int.cast_natCast] at b
      rw [(house _ 0).2.2.2.2.1, ← sub_eq_add_neg] at a
      linarith))
  have prime := M.unit (q : A.v129527) L.J (by exact_mod_cast hq.ne') ((house _ 0).2.1.trans (by
    have := int q L.J (by linarith) (by
      simpa using (Real.log_le_iff_le_exp (by exact_mod_cast hq)).1 (w255491.trans un.range.2.2.2.2))
    rwa [Int.cast_natCast] at this))
  refine M.mono (M.and (M.w298296 below ⟨sum.1, fun 𝒮 => (sum.2 𝒮).trans (mul_le_mul_of_nonneg_left
    ((add_le_add hu le_rfl).trans un.height.2.2.2.2.2.1) (by positivity))⟩ L.S.w890138)
        (M.and units prime))
    (by rw [Finset.card_fin]; exact un.w456622.1) fun P hP ⟨small, nodes, hq'⟩ => ?_
  rw [map_natCast] at hq'
  have unit : IsUnit ((q ^ m : ℕ) : v608917 P.1) := by rw [Nat.cast_pow]; exact hq'.pow m
  obtain ⟨t, ht⟩ := unit.dvd (a := P.2 s)
  have off : ∀ v, IsUnit (t - (N v : v608917 P.1)) := fun v => by
    have := nodes v (Finset.mem_univ v)
    rw [map_sub, map_mul, map_intCast, map_natCast, ht, mul_comm (N v : v608917 P.1),
        ← mul_sub] at this
    exact isUnit_of_mul_isUnit_right this
  refine ⟨t, unit, ht.symm, off, (pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero).1
      ((red P s _ t ?_ unit ht.symm off).trans
    ((mul_le_mul_of_nonneg_left small (by positivity)).trans un.w286316.2.1))⟩
  exact ((Nat.mul_le_mul_left 2 un.weight.2.2.1).trans_lt hN.low.2.2.2).trans_le (L.S.hP P hP).1
end w638772
open w638772

set_option maxHeartbeats 600000 in
theorem w689794 : w419877 := by
  intro w072617 house point move w081356 metric gram w755921 finish order w284285 full aux w014570 A n L hN 𝒜
      σ _ _ _ _ B _ z w o top
    bot s Y D c w654594 w572015 w727026 hs hY off lift Z w024166
  obtain ⟨y, ⟨fin, w501155, hD⟩, rep⟩ := lift Z w024166
  obtain ⟨K, k, un⟩ : ∃ K k, w626514 L K k := ⟨_, _, w849280 hN⟩
  have M := w072617 L.S
  obtain ⟨sq, weights, levels, -⟩ := order L.S o w654594.order
  obtain ⟨h0, w322436, hT, below, errs, -, w806956, w276988⟩ := un.height
  obtain ⟨-, w900502, w616537, space⟩ := un.w456622
  obtain ⟨w510753, w574912, w292051, x1, w955980⟩ := un.range
  have sep : v405171 top bot := ⟨fun β β' h =>
      Sum.inl_injective (w572015.1 (a₁ := .inl β) (a₂ := .inl β') h),
    fun β β' h => Sum.inl_ne_inr (w572015.1 (a₁ := .inl β) (a₂ := .inr β') h)⟩
  have w441057 : (c : ℝ) + 10 ≤ L.U := by exact_mod_cast w654594.w361913
  have w121314 : ∑ α, o α ≤ L.U := le_of_add_le_left w654594.sum
  have card : Fintype.card 𝒜 ≤ L.N := le_of_add_le_left w654594.card
  have w837908 := hN.w987722.1
  have w873955 := un.w286316.1
  have w310890 : 0 ≤ L.μ₁ := by linarith
  have w942649 : c * L.ε + 10 * L.ε ≤ L.U * L.ε :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right w441057 (by linarith))
  have w125023 : c * L.μ₁ + 10 * L.μ₁ ≤ L.U * L.μ₁ :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right w441057 w310890)
  have w002935 : ∀ p, L.π ≤ p → L.S.w889322 Z p :=
      fun p hp P hP => ((w081356 Z _ L.x w024166).1 L.S w654594.w641148 P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.w987722).trans hp)⟩
  have frames : ∀ P ∈ L.S.W, w999350 P w → ∀ t, w999350 P (w025540 top bot (fun _ => t) w) :=
      fun P hP f t =>
    let ⟨E, hE⟩ := w002935 _ le_rfl P hP
    ((point L.S P w E hP f hE.1).w381272 top bot _ sep).1
  rcases Nat.eq_zero_or_pos (∑ α, o α) with zero | pos
  · have none : ∀ α, o α = 0 := fun α => Finset.sum_eq_zero_iff.1 zero α (Finset.mem_univ α)
    refine ⟨y, ⟨fin, w501155, hD.trans (by push_cast; linarith)⟩,
        M.mono rep (by push_cast; linarith) fun P hP h =>
      ⟨frames P hP h.1 s, fun E hE => ?_⟩⟩
    rw [((point L.S P w E hP h.1 hE.1).w381272 top bot _ sep).2 _ fun β =>
        .inr fun l => by rw [levels, levels, none, none]]
    exact (h.2 E hE).trans (by push_cast; linarith)
  have w450000 := L.S.w963999
  have w514260 : ((∑ α, o α : ℕ) : ℝ) ≤ L.U := Nat.cast_le.2 w121314
  have w453975 : w684347 top o * L.S.κ ≤ w113447 L.S (w308158 o) 0 ^ 2 :=
    sq ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.2 (w897586 sep.1 o)) w450000
  have w560085 : w113447 L.S (w308158 o) 0 ^ 2 ≤ L.U * L.S.κ := sq ▸ mul_le_mul_of_nonneg_right w514260 w450000
  obtain ⟨small, w961391, w919816, w598983⟩ := un.norm (w113447 L.S (w308158 o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left w450000 (by exact_mod_cast pos)) w560085
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have w575353 : 0 < w113447 L.S (w308158 o) 0 := by linarith
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have w568829 := un.weight.1
  have w822667 : ∑ v : Fin (K + 2), v467792 v = (k : ℝ≥0) :=
      NNReal.eq (by rw [NNReal.coe_sum, w887932, NNReal.coe_natCast, w568829])
  have obj : A.v011500 L.ρ L.top y := ⟨fin, w501155, hD.trans (below D c w654594.ht (by linarith))⟩
  have w744651 := h0.trans hT
  have w122443 : (L.U : ℝ) ^ 32 * L.top ≤ k * ((L.U : ℝ) ^ 32 * L.top) :=
      le_mul_of_one_le_left (by linarith) (by linarith)
  have low : ∀ {R : ℕ} {X : ℝ} {x : A.M.F}, A.v011500 (R * L.ρ) X x → R ≤ K + 2 → X ≤
      k * ((L.U : ℝ) ^ 32 * L.top) → L.S.w135607 x :=
    fun h hR hX => ⟨h.1, h.2.1.mono ((Nat.mul_le_mul_right _ hR).trans w510753),
        h.2.2.trans (hX.trans w806956)⟩
  have w118672 : w932892 (w060389 1 (v987712 id Z)) Z L.π :=
    le_trans (show v780494 (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [w080701.v780494]) w837908.le
  have w451665 : w673423 id (w025540 top bot (fun _ => s) w) (w025540 top bot (fun _ => s) w) :=
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, w619630⟩ := w727026 Z w024166
  have label : ∀ P ∈ L.S.W, L.S.w557519 P Z w (w308158 o) y (c * L.ε) (100 * L.π) → ∀ N :
      ℤ, |(N : ℝ)| ≤ Real.exp Y →
      L.S.w557519 P Z (w025540 top bot (fun _ => N) w) (w308158 o) (g N • y) (c * L.ε) (95 * L.π) :=
          fun P hP h N hN' => by
    obtain ⟨φ, o₁, o₂⟩ := w619630 N hN'
    have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g N) _ w024166.1 o₁ o₂
    exact ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
  have s0 : 0 ≤ w168457 s := (house s 0).1.trans (house s 0).2.1
  have node : ∀ {v j : ℕ}, v < j → |((-((v : ℤ) + 1) : ℤ) : ℝ)| ≤ j := fun {v j} h => by
    rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
    exact_mod_cast h
  have w918280 : ((L.U ^ 13 : ℕ) : ℝ) ≤ Real.exp L.x := by exact_mod_cast w292051
  obtain ⟨C₀, hC₀⟩ := full L hN Z w o top bot y
      (fun v => g (-((v : ℕ) + 1))) c _ w654594.order w121314 w572015 obj
    (M.mono rep le_rfl fun P hP h => ⟨h.1, fun v => label P hP h _
      ((node v.2).trans (w918280.trans (Real.exp_le_exp.2 (by linarith))))⟩)
  obtain ⟨w453781, w370594⟩ := hC₀ s (by linarith) fun v w573381 => off _ (by exact_mod_cast node w573381)
  obtain ⟨y', obj', w177215⟩ := finish L hN Z Z id _ _ (w308158 o) (C₀.v892529 s) 1 ((L.U ^ 13 : ℕ) : ℝ≥0)
      ((L.U : ℝ) ^ 32 * L.top)
    (c * L.ε + L.ε / 2) _ (Nat.cast_pos.2 (lt_of_lt_of_le (by omega) un.weight.2.2.1)) w453781.1
    (w453781.2.2.trans_eq (by push_cast; ring)) (M.mono w370594 le_rfl fun P hP h =>
      ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; ring)⟩)
          (w002935 _ le_rfl) w024166.1 w118672
    w451665 card (weights.trans w514260)
  have w460537 : L.S.w135607 y := low (R := 1) (by rwa [one_mul]) (by omega) (by linarith)
  have w738821 : L.S.w135607 y' := low (R := 1) (by rwa [one_mul]) (by omega) w122443
  have ny := abs_le.1 (metric L.S Z _ _ _ y y _ _ _ _ _ (w002935 _ (by linarith)) w460537 w460537 rep rep
      (by linarith)).2.2.1
  have w479669 := abs_le.1 (metric L.S Z _ _ _ y' y' _ _ _ _ _ (w002935 _ (by linarith)) w738821 w738821 w177215 w177215
      (by linarith)).2.2.1
  have sne : s ≠ 0 := by simpa using off 0 (by positivity)
  obtain ⟨q, w866407, qx, w073250, twist⟩ := aux L hN Z z w o top bot y y' g
      (fun v : Fin (K + 2) => -((v : ℕ) + 1)) s Y c w024166
    ⟨w654594.card, w654594.w641148, w654594.order, w654594.sum, le_trans (by simp) w654594.ht,
        le_of_add_le_right w654594.w361913⟩
    (le_of_add_le_left w654594.w361913) w572015 obj rep w619630 hY (by simpa using un.weight.2.2.1)
        (fun v =>
      ⟨neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v)
                       (le_trans v.2 un.weight.2.2.1)), by
        refine (mul_le_mul ((node (v.2.trans_le un.weight.2.2.1)).trans w918280) w292051 (by positivity)
            (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith⟩) obj' (by linarith [w479669.2]) sne (by linarith)
  have w087246 : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  obtain ⟨m, m0, lo, hi⟩ := w027893 (a := NumberField.house (s : A.F)) w087246
      ((le_max_right 1 _).trans_eq
    (Real.exp_log (one_pos.trans_le (le_max_left _ _))).symm) (Real.one_le_exp s0)
  have w117456 : ((K + 2 : ℕ) : ℝ) * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y := by
    have a := mul_le_mul w574912 (mul_le_mul_of_nonneg_right
        ((Real.log_le_iff_le_exp (by linarith)).1 qx)
      (Real.exp_pos (w168457 s)).le) (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add, ← Real.exp_add] at a
    refine le_trans ((mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq ?_)
        (a.trans (Real.exp_le_exp.2 (by linarith)))
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_comm _ _))
  have w104601 : ∀ v : Fin (K + 2), |((-(((v : ℕ) : ℤ) + 1) : ℤ) : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤
      Real.exp Y := fun v =>
    (mul_le_mul_of_nonneg_right (node v.2) (by positivity)).trans w117456
  have w246276 : m * Real.log (q : ℕ) ≤ 2 * L.J := by
    rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact ((le_mul_of_one_le_left (by positivity) (by push_cast; linarith)).trans w117456).trans
        (Real.exp_le_exp.2 hY)
  have w239648 : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨w681197, w305471⟩ := twist m m0
  obtain ⟨N, w606045⟩ : ∃ N : Fin (K + 2) → ℤ, N = fun v : Fin (K + 2) => -(((v : ℕ) : ℤ) + 1) :=
      ⟨_, rfl⟩
  have w314287 : ∀ v, N v ≠ 0 := fun v => by rw [w606045]; simp only; omega
  have w825476 : ∀ v, |((N v * ((q : ℕ) ^ m : ℕ) : ℤ) : ℝ)| ≤ Real.exp Y := fun v => by
    rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast, Nat.cast_pow, w606045]
    exact w104601 v
  choose p w189907 close using w302418 fin w501155 un.weight.2.2.2 (K := K)
  obtain ⟨G, hG⟩ : ∃ G : Fin (K + 2) → w354531, G = fun v => g (N v * ((q : ℕ) ^ m : ℕ)) := ⟨_, rfl⟩
  obtain ⟨C⟩ := L.S.w727006.w482450.w701285 (K + 2) L.ρ (K + 2) N (fun v => G v • p v)
    (fun v v' h => Fin.ext (by rw [w606045] at h; simp only at h; omega))
        (fun v => by rw [w606045]; exact_mod_cast node v.2) (by omega)
    fun v => ⟨(w189907 v).1.v481252 _, w352097.w028290 (w189907 v).2.1 _⟩
  have w830506 : ∑ v, A.D (G v • p v) ≤ k * A.D y := by
    refine (Finset.sum_le_sum fun v _ =>
        (A.w316874 (G v) (w189907 v).1).trans_le (w189907 v).2.2).trans_eq ?_
    rw [← Finset.sum_mul, w887932, w568829]
  have ne : ∀ v, s ≠ N v * ((q : ℕ) ^ m : ℕ) :=
      fun v => w403986 (pow_pos q.2.pos m) (w314287 v) (by exact_mod_cast lo)
  have w040448 := mul_le_mul_of_nonneg_left obj.2.2 (Nat.cast_nonneg (α := ℝ) k)
  have good := M.and rep (w198258 w072617 house hN un C q.2.pos qx (w830506.trans w040448)
      (by linarith) ne fun v =>
    (w825476 v).trans (Real.exp_le_exp.2 hY))
  obtain ⟨w408283, w578647⟩ := hN.w771921.1.fin C s _ ne (pow_pos q.2.pos m)
  have close' : ∀ v, dist (G v • p v) (v467792 v • G v • y) ≤ 2 := fun v => by
    rw [show (v467792 v • G v • y : A.M.F) =
        G v • v467792 v • y from (A.tow058570.w527087 _ _ _).symm, _root_.dist_smul]
    exact close v
  have w351979 : ∀ P ∈ L.S.W, L.S.w557519 P Z w (w308158 o) y (c * L.ε) (100 * L.π) → ∀ E,
      w395727 ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (Function.Injective fun v => (N v : ZMod P.1)) ∧ (∀ v, dist (A.w420401 P (G v • y))
        (L.S.v749107 (w025540 top bot (fun _ => (N v : A.v129527) * ((q : ℕ) ^ m : ℕ)) w) (w308158 o) P E) ≤
            c * L.ε) ∧
      ∀ v, dist (A.w420401 P (G v • p v)) (v467792 v • A.w420401 P (G v • y)) ≤ 2 := fun P hP h E hE => by
    refine ⟨w606045 ▸ w877747 ?_, fun v => ?_, fun v => ?_⟩
    · have := hN.low.2.2.2.trans_le (L.S.hP P hP).1
      have := un.weight.2.2.1
      omega
    · have := (label P hP h _ (w825476 v)).2 E ⟨hE.1, hE.2.trans (by linarith)⟩
      rw [Int.cast_mul, Int.cast_natCast] at this
      rw [hG]
      exact this
    · rw [← v166225.w817772]
      exact ((v166225.w586893 P).dist_le_mul _ _).trans
          (by rw [NNReal.coe_one, one_mul]; exact close' v)
  have w070409 : L.S.w710721 Z (w025540 top bot (fun _ => s) w) ((k : ℝ≥0) • w308158 o)
      (w029595 C s ((q : ℕ) ^ m))
      ((k : ℝ≥0) * (c * L.ε + L.ε / 2)) (90 * L.π) (c * L.μ₁ + L.μ₁) :=
    M.mono good le_rfl fun P hP ⟨h, t, unit, ht, nodes, hx⟩ => ⟨frames P hP h.1 s, fun E hE => by
      obtain ⟨inj, l₁, l₂⟩ := w351979 P hP h E hE
      have := w800610 l₁ l₂ hx inj
          (((w284285 L.S P w E top bot o hP h.1 hE.1 w572015 w654594.order).fibre K _ N v467792 s t
        unit ht inj nodes (if_pos (by simp)) (if_pos (by simp)) fun v => by
          unfold v467792; split_ifs <;> norm_num).trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (w453975.trans w560085) zero_le_two)))
      rw [w822667, ← w568829] at this
      rw [v501792.v749107, (L.S.cont P hP).w515110.smul E _ k _ hE.1 (frames P hP h.1 s), NNReal.coe_natCast]
      exact this.trans (by linarith [un.w286316.2.2])⟩
  obtain ⟨P, hP, ⟨⟨h, t, unit, ht, nodes, hx⟩, h'⟩, us⟩ := M.w701285 (M.and (M.and good w177215)
    (M.unit s (2 * L.J) sne ((house s 0).2.1.trans (by linarith)))) (by linarith)
  obtain ⟨E, hE⟩ := w002935 (90 * L.π) (by linarith) P hP
  have w745764 : w395727 ((P.1 : ℕ) ^ n) Z E (100 * L.π) := ⟨hE.1, hE.2.trans (by linarith)⟩
  obtain ⟨inj, l₁, l₂⟩ := w351979 P hP h E hE
  have w727006 := w284285 L.S P w E top bot o hP h.1 hE.1 w572015 w654594.order
  have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (w308158 o) (w308158 o)).2
  have hm : w357961.v296260 (A.M.Sub Unit) = 1 := A.v296260
  have w043798 : ∀ (a : w354531) (x : A.M.F), w225675 (a • x) = w225675 x := fun a x =>
    (pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1
        (by rw [← w206583, ← w206583]; exact A.tow058570.w808764 a x x)
  have lower := w698669 (fun v => (l₁ v).trans (show _ ≤ L.U * L.ε by linarith)) l₂ hx
      w755921 w575353 small
    (fun v => (v166225.w466093 P _).trans (w043798 _ y)) (fun v => (hr _).1) (hr s).1 (hr s).2.1
    (w727006.w482450 _ _ N _ s t unit ht inj nodes)
  rw [← w767305, v166225.w466093] at lower
  have upper : w225675 (w029595 C s ((q : ℕ) ^ m)).w219048 ≤ k * (w113447 L.S (w308158 o) 0 + L.U * L.ε) := by
    have d := w800610 l₁ l₂ hx inj
        ((w727006.fibre K _ N v467792 s t unit ht inj nodes (if_pos (by simp))
      (if_pos (by simp)) fun v => by unfold v467792; split_ifs <;> norm_num).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (w453975.trans w560085) zero_le_two)))
    have w881442 : w225675 (A.w420401 P (w029595 C s ((q : ℕ) ^ m))) ≤ _ + w903466.w225675
        ((∑ v : Fin (K + 2), v467792 v) •
      L.S.v749107 (w025540 top bot (fun _ => s) w) (w308158 o) P E) := dist_triangle _ _ 0
    rw [v166225.w466093, w889675, (hr s).1] at w881442
    rw [w822667, ← w568829] at d
    rw [w822667, NNReal.coe_natCast] at w881442
    linarith [w560912.w257955 hm (w029595 C s ((q : ℕ) ^ m)), un.w286316.2.2,
      mul_le_mul_of_nonneg_left (show c * L.ε + L.ε / 2 ≤ L.U * L.ε by linarith)
          (Nat.cast_nonneg (α := ℝ) k)]
  have w007073 : ∑ v, w225675 (G v • p v).w219048 ≤ (2 + K / 2) * w225675 y + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (v467792 v : ℝ) * w225675 y + 2) fun v _ =>
        ?_).trans_eq ?_
    · have w881442 : w225675 (p v) ≤ _ + w903466.w225675 (v467792 v • y) := dist_triangle (p v) (v467792 v • y) 0
      rw [w889675] at w881442
      linarith [w560912.w257955 hm (G v • p v), w043798 (G v) (p v), close v]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, w887932]
      simp
      ring
  have prod := w182498 P (e := L.U * L.ε) ((h.2 E w745764).trans (by linarith))
      ((h'.2 E w745764).trans (by linarith))
    ((point L.S P _ E hP h.1 hE.1).metric (w308158 o) (w308158 o)).2.2.1
  have w686324 := w727006.gram s us
  simp only [show w025540 top bot (fun _ => (0 : A.v129527)) w = w by funext α l; simp [w025540]] at w686324
  rw [w686324, (hr s).1] at prod
  obtain ⟨w933988, w685864⟩ := un.small
  have μ₀ : 0 ≤ w684347 top o * L.S.κ := mul_nonneg (Nat.cast_nonneg _) w450000
  generalize w684347 top o * L.S.κ = μ at *
  generalize w113447 L.S (w308158 o) 0 = r at w453975 small w961391 w919816 w598983 w575353 ny lower upper prod
  have e1 : 0 ≤ L.U * L.ε := by linarith
  have re := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith) e1
  have w733923 := mul_le_mul_of_nonneg_right (show w225675 y.w219048 ≤ L.U * L.S.lam by linarith [ny.2]) e1
  have p₁ : 0 ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 := by positivity
  have p₂ : 0 ≤ K * (L.U * L.ε) ^ 2 := by positivity
  have p₃ := mul_nonneg w575353.le e1
  have w464261 := w965740 (S := ∑ v, w225675 (G v • p v).w219048)
      (G := μ + K * (L.U * L.ε) ^ 2 + r * (5 * (L.U * L.ε)))
    (lam := 2 * r) (κ₁ := μ + (L.S.lam : ℝ) ^ 2 / L.U / 10) (w603083 _) (Nat.cast_nonneg k) e1
        (by linarith) (by linarith)
    upper (by linarith [mul_le_mul_of_nonneg_right w007073 w575353.le, mul_le_mul_of_nonneg_left w685864 w575353.le])
        (by linarith)
    (by linarith) (by linarith)
  have law := fun (x : A.M.F) R f l => (hN.w771921.1.w464261 C q m R s x f l
      (by have := un.weight.2.2.1; omega) w314287
    w073250.pow_right lo).trans (show _ ≤ _ +
        (m * Real.log (q : ℕ) * (k * (μ + (L.S.lam : ℝ) ^ 2 / L.U / 10)) + L.h) by
      rw [add_assoc, add_assoc]
      exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left w464261 w239648) errs))
  have w456038 : (1 : ℝ) ≤ k := by linarith
  have w202795 := mul_le_mul_of_nonneg_right w456038 h0
  have w891975 : L.S.w135607 (w029595 C s ((q : ℕ) ^ m)) := by
    have flat := law (((0 : ℕ) : ℝ≥0) • y) _ (fin.smul _) (w501155.smul 0)
    simp only [v166225.w781854, Nat.cast_zero, w903466.v720974, w877358.w016002, w877358.w206923, mul_zero,
        sub_zero] at flat
    refine low ⟨w408283, w578647, flat⟩ le_rfl ?_
    have a := mul_le_mul_of_nonneg_left ((mul_le_mul w246276
        (show μ + (L.S.lam : ℝ) ^ 2 / L.U / 10 ≤ 2 * r ^ 2 by linarith)
      (by linarith) (by linarith)).trans w598983) (Nat.cast_nonneg (α := ℝ) k)
    linarith [mul_le_mul_of_nonneg_left w276988 (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α := ℝ) k)]
  have w801263 : L.S.w135607 ((k : ℝ≥0) • y') :=
      low ⟨obj'.1.smul _, obj'.2.1.smul k, le_rfl⟩ un.weight.2.1 (by
    rw [← A.w577488 _ 0, A.w179796, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _))
  have w560302 := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (w002935 _ (by linarith)) w891975 w801263 w070409
      (M.mono w177215 le_rfl
    fun P hP h => (move L.S P Z _ _ y' _ _ hP
        ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul k)
    (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at w560302
  have total := w014570 q y y' _ _ G v467792 m _ _ (5 * (L.U * L.ε)) 2 _
      (law ((m : ℝ≥0) • y) _ (fin.smul _) (w501155.smul m)) rfl
    close' (fun v => by rw [hG, w606045, Nat.cast_pow]; exact w305471 v (w104601 v)) (by
      rw [w822667, NNReal.coe_natCast]
      have a := mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (Nat.cast_nonneg (α := ℝ) k)
      linarith [hN.low.2.2.1]) w681197
  rw [w822667, NNReal.coe_natCast, Fintype.card_fin] at total
  have bracket : k * (w530770 y.w219048 y'.w219048 + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - w225675 y.w219048 ^ 2 + 2 *
      (5 * (L.U * L.ε)) * w225675 y.w219048) +
      (K + 2 : ℕ) * 2 * w225675 y.w219048 ≤ k * (-μ + (L.S.lam : ℝ) ^ 2 / L.U / 10) := by
    have sq' := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith)
        (show _ ≤ w225675 y.w219048 by linarith [ny.1]) 2
    have a : ((K + 2 : ℕ) : ℝ) * 2 * w225675 y.w219048 ≤ k * (w225675 y.w219048 * (L.U * L.ε)) := by
      refine (mul_le_mul_of_nonneg_right (show _ ≤ L.U * L.ε by push_cast; linarith)
          (w603083 _)).trans ?_
      exact (mul_comm _ _).trans_le (le_mul_of_one_le_left (mul_nonneg (w603083 _) e1) w456038)
    refine (add_le_add le_rfl a).trans ((mul_add _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    linarith [sq_nonneg (L.U * L.ε)]
  have height : A.D (w029595 C s ((q : ℕ) ^ m)) ≤
      (k : ℝ≥0) * (L.S.κ * D + (c + 1 : ℕ) * L.w630835 + (c + 1 : ℕ) * L.h) := by
    have a := mul_le_mul_of_nonneg_left bracket w239648
    have b := mul_le_mul_of_nonneg_right w246276 (show 0 ≤ k * ((L.S.lam : ℝ) ^ 2 / L.U) by positivity)
    have e : k * L.w630835 = L.J * (k * ((L.S.lam : ℝ) ^ 2 / L.U)) := by rw [w140411.w630835]; ring
    push_cast
    linarith [mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) k),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) k) w322436]
  obtain ⟨x, w162562, w515904⟩ := finish L hN Z Z id _ _ (w308158 o) _ 1 k _ _ _
      (by exact_mod_cast one_pos.trans_le w456038) w408283 height
    w070409 (w002935 _ le_rfl) w024166.1 w118672 w451665 card (weights.trans w514260)
  refine ⟨x, w162562, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at w515904

end w439130.w906888.w682013.v992012

import P.M73764
import P.M12673

namespace w242173.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ}

namespace w047628

open MeasureTheory Filter Topology

variable {k : ℝ} {F : V n → ℂ}

noncomputable def co (k : ℝ) (F : V n → ℂ) (a : n → ℝ) (l : n → ℤ) : ℂ :=
  ∫ x in w778835 0, ex (-(k * (w040329 a ⬝ᵥ w040329 x) + 2 * (v722287 l ⬝ᵥ w040329 x))) * F (a, x)

structure v601406 (k : ℝ) (F : V n → ℂ) : Prop where
  p₁ : ∀ a x m, F (a, x + w072722 m) = ex (k * (w040329 a ⬝ᵥ v722287 m)) * F (a, x)
  p₂ : ∀ x m, F (w072722 m, x) = ex (-(k * (v722287 m ⬝ᵥ w040329 x))) * F (0, x)

omit [DecidableEq n] in
theorem v580090 (a b : n → ℝ) : ((a ⬝ᵥ b : ℝ) : ℂ) = w040329 a ⬝ᵥ w040329 b := by simp [dotProduct, w040329]

omit [DecidableEq n] in
theorem w786551 {e : (n → ℤ) × (n → ℤ) → ℤ} (he : ∀ l, l.1 ⬝ᵥ l.2 = 0 → e l = 0)
    (h : ∀ l, v159054 k (w502884 l) F = (-1 : ℂ) ^ e l • F) : v601406 k F := by
  have l1 (m : n → ℤ) : w502884 (0, m) = (0, w072722 m) := by ext i <;> simp [w502884, w072722]
  have w079641 (m : n → ℤ) : w502884 (m, 0) = (w072722 m, 0) := by ext i <;> simp [w502884, w072722]
  refine ⟨fun a x m => ?_, fun x m => ?_⟩
  · have := congrFun (h (0, m)) (a, x)
    rw [he _ (by simp), zpow_zero, one_smul, v159054, l1, sym] at this
    simp only [zero_dotProduct, zero_sub, ofReal_neg, v580090, w896475, Prod.mk_add_mk, add_zero] at this
    rw [← this, ← mul_assoc, ← w958366, dotProduct_comm]
    simp [w287139]
  · have := congrFun (h (m, 0)) (0, x)
    rw [he _ (by simp), zpow_zero, one_smul, v159054, w079641, sym] at this
    simp only [zero_dotProduct, sub_zero, v580090, w896475, Prod.mk_add_mk, add_zero, zero_add] at this
    rw [← this, ← mul_assoc, ← w958366]
    simp [w287139]

theorem w210605 (h : w421579 Ω) (hF : w750543 Ω k F) (hi : v601406 k F) (a : n → ℝ) (l : n → ℤ) :
    co k F a l = ex (k * (w040329 a ⬝ᵥ Ω *ᵥ w040329 a) + 2 * (v722287 l ⬝ᵥ Ω *ᵥ w040329 a)) * co k F 0 l := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨P, hP⟩ := h.w867373
  have p (z : n → ℂ) (m : n → ℤ) : f (z + v722287 m) = f z := by
    obtain ⟨⟨a, x⟩, rfl⟩ := P.surjective z
    have := hi.p₁ a x m
    simp only [e, w443008, w913365, w896475, ← add_assoc] at this
    rw [dotProduct_add _ _ (v722287 m), mul_add, w958366, mul_comm (ex _), mul_assoc] at this
    simpa only [hP, w443008] using mul_left_cancel₀ (w714227 _) (mul_left_cancel₀ (w714227 _) this)
  have c := const (h := fun z => ex (-(2 * (v722287 l ⬝ᵥ z))) * f z)
    (w605986 isOpen_univ (Differentiable.differentiableOn (by
      refine (w594170.comp ?_).mul hf
      unfold dotProduct
      fun_prop))) (fun z m => by
      rw [p, dotProduct_add, mul_add, neg_add, w958366, ← mul_neg _ (_ ⬝ᵥ v722287 m),
        ← dotProduct_neg, show -v722287 m = v722287 (-m) from funext fun i => by simp [v722287], w965855, mul_one])
    (Ω *ᵥ w040329 a)
  simp only [co, e, w443008, w279812, mulVec_zero, zero_dotProduct, mul_zero, zero_add, w287139, one_mul]
  rw [← c, ← integral_const_mul]
  congr 1
  funext x
  rw [← mul_assoc, ← mul_assoc, ← w958366, ← w958366]
  simp only [dotProduct_add]
  ring_nf

theorem v164489 {k : ℕ} (hk : k ≠ 0) (h : w421579 Ω) (hF : w750543 Ω k F) (hi : v601406 k F)
    (h0 : ∀ r : n → Fin k, co k F 0 (fun i => r i) = 0) : F = 0 := by
  have w450000 : (0 : ℤ) < k := by omega
  have h1 (l : n → ℤ) : co k F 0 l = 0 := by
    let r : n → Fin k := fun i => ⟨(l i % k).toNat, by
      have := Int.emod_lt_of_pos (l i) w450000
      have := Int.emod_nonneg (l i) w450000.ne'
      omega⟩
    have e : v722287 l = v722287 (fun i => r i) + (k : ℂ) • v722287 fun i => l i / k := funext fun i => by
      have h2 : l i = (r i : ℕ) + k * (l i / k) := by
        simp only [r, Int.toNat_of_nonneg (Int.emod_nonneg (l i) w450000.ne'), Int.emod_add_mul_ediv]
      simp only [v722287, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast h2
    have := w210605 h hF hi (w072722 fun i => l i / k) fun i => r i
    rw [h0, mul_zero] at this
    rw [← this, co, co]
    congr 1
    funext x
    rw [hi.p₂, ← mul_assoc, ← w958366, e, w896475, w279812]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, ofReal_natCast]
    ring_nf
  funext ⟨a, x⟩
  have c := hF.v887515
  have := v500185 (g := fun x => ex (-(k * (w040329 a ⬝ᵥ w040329 x))) * F (a, x)) (fun x m => by
    simp only [hi.p₁, w913365, w896475, dotProduct_add, ← mul_assoc, ← w958366, ofReal_natCast]
    ring_nf) (by fun_prop) fun l => by
      have := w210605 h hF hi a l
      rw [h1, mul_zero] at this
      simpa only [co, ← mul_assoc, ← w958366, neg_add, add_comm, ofReal_natCast] using this
  exact (mul_eq_zero.1 (congrFun this x)).resolve_left (w714227 _)

omit [DecidableEq n] in
theorem w169741 {α : Type} [Fintype α] {F : α → V n → ℂ} (c : ∀ i, Continuous (F i)) (g : α → ℂ)
    (a : n → ℝ) (l : n → ℤ) : co k (∑ i, g i • F i) a l = ∑ i, g i * co k (F i) a l := by
  simp only [co, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← integral_const_mul, mul_left_comm _ (g _)]
  exact integral_finsetSum _ fun i _ => int (by have := c i; fun_prop)

omit [DecidableEq n] in
theorem v601406.v078602 {α : Type} [Fintype α] {F : α → V n → ℂ} (h : ∀ i, v601406 k (F i)) (g : α → ℂ) :
    v601406 k (∑ i, g i • F i) :=
  ⟨fun a x m => by simp [(h _).p₁, Finset.mul_sum, mul_left_comm],
    fun x m => by simp [(h _).p₂, Finset.mul_sum, mul_left_comm]⟩

theorem w854739 {α : Type} [Fintype α] {F : α → V n → ℂ} (h : ∀ i, w750543 Ω k (F i)) (g : α → ℂ) :
    w750543 Ω k (∑ i, g i • F i) :=
  Finset.sum_induction _ (w750543 Ω k) (fun _ _ => w750543.add) ⟨0, differentiable_const _, by simp⟩
    fun i _ => (h i).smul _

theorem w558167 (h : w421579 Ω) : v601406 1 (w385834 Ω) := w786551 (fun _ => id) h.w518426

theorem w971586 (h : w421579 Ω) (a : n → ℝ) : co 1 (w385834 Ω) a 0 = ex (w040329 a ⬝ᵥ Ω *ᵥ w040329 a) := by
  have z : v722287 (0 : n → ℤ) = 0 := funext fun i => by simp [v722287]
  have e (l : n → ℤ) (x : n → ℝ) : ex (v722287 l ⬝ᵥ (Ω *ᵥ v722287 l + 2 • w040329 x)) =
      ex (v722287 l ⬝ᵥ Ω *ᵥ v722287 l) * ex (2 * (v722287 l ⬝ᵥ w040329 x)) := by
    rw [dotProduct_add, w958366, dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat]
  have n1 (l : n → ℤ) (x : n → ℝ) : ‖ex (2 * (v722287 l ⬝ᵥ w040329 x))‖ = 1 := by
    rw [← w896475, ← v580090, ex, norm_exp]
    simp
  have w570428 (l : n → ℤ) : ‖ex (v722287 l ⬝ᵥ Ω *ᵥ v722287 l)‖ =
      Real.exp (-(Real.pi * (w072722 l ⬝ᵥ Ω.map im *ᵥ w072722 l))) := by
    rw [ex, norm_exp]
    simp [v722287, w072722, dotProduct, mulVec]
  have h1 : co 1 (w385834 Ω) 0 0 = 1 := by
    simp only [co, w385834, v384309, w443008, w279812, z, zero_dotProduct, mulVec_zero, mul_zero, zero_add,
      neg_zero, w287139, one_mul]
    change ∫ x in w778835 0, ∑' l : n → ℤ, ex (v722287 l ⬝ᵥ (Ω *ᵥ v722287 l + 2 • w040329 x)) = 1
    simp only [e]
    rw [← integral_tsum_of_summable_integral_norm (fun l => int (by fun_prop)) (by
      simpa [n1, w570428, measureReal_def, w907786] using w196222 h.2)]
    simp only [integral_const_mul, w775305]
    rw [tsum_eq_single 0 fun l hl => by simp [hl]]
    simp [z, w287139]
  rw [w210605 h h.w499379 (w558167 h), h1]
  simp [z]

theorem w355684 {q : ℂ → ℂ} {q' τ : ℂ} (h : HasDerivAt q q' τ) :
    HasDerivAt (fun u => ex (q u)) (Real.pi * I * q' * ex (q τ)) τ := by
  rw [mul_comm]
  exact (h.const_mul _).cexp

end w047628

open w047628

theorem w421579.w202960 (h : w421579 Ω) : w385834 Ω ≠ 0 := by
  intro e
  have := w971586 h 0
  rw [e] at this
  exact w714227 _ (this.symm.trans (by simp [co]))

theorem w421579.v815322 (h : w421579 Ω) {k : ℕ} (hk : k ≠ 0) {α : Type} [Fintype α] {F : α → V n → ℂ}
    (hF : ∀ i, w750543 Ω k (F i))
    (hl : ∀ i l, v159054 k (w502884 l) (F i) = (-1 : ℂ) ^ (k * (l.1 ⬝ᵥ l.2)) • F i)
    (hi : LinearIndependent ℂ F) : Fintype.card α ≤ k ^ Fintype.card n := by
  have w674330 := fun i => w786551 (k := k) (e := fun l => k * (l.1 ⬝ᵥ l.2)) (fun l e => by simp [e]) (hl i)
  have : LinearIndependent ℂ fun i (r : n → Fin k) => co k (F i) 0 fun j => r j :=
    Fintype.linearIndependent_iff.2 fun g hg => Fintype.linearIndependent_iff.1 hi g
      (v164489 hk h (w854739 hF g) (v601406.v078602 w674330 g) fun r => by
        rw [w169741 fun i => (hF i).v887515]
        simpa using congrFun hg r)
  simpa using this.fintype_card_le_finrank

theorem w421579.v633342 (h : w421579 Ω) {F : V n → ℂ} (hF : w750543 Ω 1 F)
    (hl : ∀ l, v159054 1 (w502884 l) F = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • F) : ∃ c : ℂ, F = c • w385834 Ω := by
  have h1 : ∀ i : Fin 2, w750543 Ω 1 (![F, w385834 Ω] i) := Fin.forall_fin_two.2 ⟨hF, h.w499379⟩
  have h2 : ∀ i : Fin 2, v601406 1 (![F, w385834 Ω] i) :=
    Fin.forall_fin_two.2 ⟨w786551 (fun _ => id) hl, w558167 h⟩
  have := v164489 (k := 1) one_ne_zero h (F := ∑ i, ![1, -co 1 F 0 0] i • ![F, w385834 Ω] i)
    (by rw [Nat.cast_one]; exact w854739 h1 _) (by rw [Nat.cast_one]; exact v601406.v078602 h2 _) fun r => by
      rw [Nat.cast_one, w169741 fun i => (h1 i).v887515,
        show (fun i => ((r i : ℕ) : ℤ)) = 0 from funext fun i => by simp]
      simp [w971586 h, w279812, w287139]
  exact ⟨co 1 F 0 0, by simpa [add_neg_eq_zero] using this⟩

theorem w421579.w811086 (h : w421579 Ω) (h' : w421579 Ω') {c : ℂ} (k : w385834 Ω = c • w385834 Ω') : Ω = Ω' := by
  have e (a : n → ℝ) : ex (w040329 a ⬝ᵥ Ω *ᵥ w040329 a) = c * ex (w040329 a ⬝ᵥ Ω' *ᵥ w040329 a) := by
    rw [← w971586 h, ← w971586 h', k, co, co, ← MeasureTheory.integral_const_mul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  have c1 : c = 1 := by simpa [w279812, w287139] using (e 0).symm
  refine sub_eq_zero.1 (w098123 (h.1.sub h'.1) fun a => ?_)
  obtain ⟨q, hq⟩ : ∃ q, q = w040329 a ⬝ᵥ (Ω - Ω') *ᵥ w040329 a := ⟨_, rfl⟩
  have e1 (t : ℝ) : ex (t ^ 2 * q) = 1 := by
    have := e (t • a)
    rw [c1, one_mul, show w040329 (t • a) = (t : ℂ) • w040329 a from funext fun i => by simp [w040329]] at this
    refine mul_right_cancel₀ (w714227 (((t : ℂ) • w040329 a) ⬝ᵥ Ω' *ᵥ ((t : ℂ) • w040329 a))) ?_
    rw [one_mul, ← w958366, ← this, hq]
    simp only [sub_mulVec, dotProduct_sub, mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    ring_nf
  have d := (w355684 (((hasDerivAt_id ((1 : ℝ) : ℂ)).fun_pow 2).mul_const q)).comp_ofReal
  simp only [id, e1] at d
  rw [← hq]
  simpa using d.unique (hasDerivAt_const _ _)

theorem w298755 {U : Set ℂ} (hU : IsOpen U) {W : ℂ → Matrix n n ℂ}
    (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) U) (h : ∀ u ∈ U, w421579 (W u)) {τ c : ℂ}
    (hτ : τ ∈ U) (k : ∀ a, IsRat a → deriv (fun u => w385834 (W u) a) τ = c * w385834 (W τ) a) (i j : n) :
    deriv (fun u => W u i j) τ = 0 := by
  let Φ : ℂ × (n → ℂ) × (n → ℂ) → ℂ := fun z =>
    ex (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * v384309 (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((n → ℂ) × (n → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 i j) (U ×ˢ Set.univ) :=
    (hW i j).comp differentiableOn_fst fun _ hz => hz.1
  have w617143 : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have w464246 : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (w605986 o (w594170.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 w617143 j)))).mul (w453199 o w w617143 fun z hz => h _ hz.1)
  have e1 : (fun a : V n => fderiv ℂ Φ (τ, w040329 a.1, w040329 a.2) (1, 0)) = fun a => c * w385834 (W τ) a :=
    Continuous.ext_on w602049 ((w504350 w464246).comp_continuous
      (f := fun a : V n => (τ, w040329 a.1, w040329 a.2)) (by fun_prop) fun _ => ⟨hτ, trivial⟩)
      (continuous_const.mul (h τ hτ).w499379.v887515)
      fun a ha => (w747510 w464246 hτ (w040329 a.1, w040329 a.2)).deriv.symm.trans (k a ha)
  let D : Matrix n n ℂ := of fun i j => deriv (fun u => W u i j) τ
  have e2 (a : n → ℝ) : Real.pi * I * (w040329 a ⬝ᵥ D *ᵥ w040329 a) = c := by
    have d1 := w675455 hU w464246 (p := fun x => (w040329 a, w040329 x)) (by fun_prop)
      (w := fun x => ex (-((1 : ℝ) * (w040329 a ⬝ᵥ w040329 x) + 2 * (v722287 0 ⬝ᵥ w040329 x)))) (by fun_prop) hτ
    have d2 : HasDerivAt (fun u => w040329 a ⬝ᵥ W u *ᵥ w040329 a) (w040329 a ⬝ᵥ D *ᵥ w040329 a) τ :=
      HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ =>
        ((hW i j).hasDerivAt (hU.mem_nhds hτ)).mul_const _).const_mul _
    have d3 := d1.unique ((w355684 d2).congr_of_eventuallyEq
      (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => w971586 (h u hu) a))
    simp only [fun x => congrFun e1 (a, x), mul_left_comm _ c,
      MeasureTheory.integral_const_mul] at d3
    change c * co 1 (w385834 (W τ)) a 0 = _ at d3
    rw [w971586 (h τ hτ)] at d3
    exact (mul_right_cancel₀ (w714227 _) d3).symm
  have c0 : c = 0 := by simpa [w279812] using (e2 0).symm
  have s : D.IsSymm := IsSymm.ext fun i j => Filter.EventuallyEq.deriv_eq
    (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => (h u hu).1.apply i j)
  exact congrFun (congrFun (w098123 s fun a => by simpa [c0] using e2 a) i) j

end w242173.K

import P.M50877
import P.M50957

set_option autoImplicit false
noncomputable section
namespace w258468.w372792.C
open IntermediateField Set w803620 w740347.w196953.J MvPolynomial
open w955610 (Over)
variable {k K S σ τ ρ : Type} [Field k] [Field K] [Field S] [Algebra k K] [Algebra k S] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  {O : ValuationSubring K} {u h : σ → K} {E D' : σ → Derivation k K K} {i : σ} {π g : K} {m : ℕ}

theorem w141647 (m : ℕ) : m - m ⌈/⌉ 1 = 0 := by simp
theorem w514658 (m : ℕ) : m + 1 - (m + 1) ⌈/⌉ (m + 1) = m := by
  have := smul_ceilDiv (β := ℕ) (Nat.succ_pos m) 1
  rw [smul_eq_mul, mul_one] at this
  rw [this, Nat.add_sub_cancel]
theorem w000499 (p : w369767 O π) {γ : O.ValueGroup} {c : ℕ} (a : w588642 E O m (g * π ^ (m - c)) γ) : w588642 E O m (g * π ^ m) γ := by
  have := a.smul (g' := π ^ (m - (m - c))) (γ' := γ) (mul_le_of_le_one_left' (by rw [map_pow]; exact pow_le_one' p.2.1.le _))
  rwa [mul_left_comm, ← pow_add, Nat.sub_add_cancel (Nat.sub_le m c)] at this
theorem v709357 (p : w369767 O π) {a : K} (n : a ∉ O) : O.valuation (a * π)⁻¹ ≤ 1 := by
  have a1 := not_le.1 (mt (O.valuation_le_one_iff a).1 n)
  have := p.2.2 a⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ a1)
  rw [mul_inv, map_mul, map_inv₀ _ π, ← div_eq_mul_inv]
  exact div_le_one_of_le₀ this zero_le'
theorem w403882 (p : w369767 O π) {a : K} (n : a ∉ O) (b : w588642 E O (m + 1) (a * (g * π ^ (m + 1))) 1) : w588642 E O (m + 1) (g * π ^ m) 1 := by
  have a0 : a ≠ 0 := fun z => n (z ▸ O.zero_mem)
  have := p.1
  convert b.smul ((mul_one _).trans_le (v709357 p n)) using 1
  field_simp
  ring
theorem w269537 {ι : Type} [Fintype ι] {x : ι → K} (a : w588642 E O m g (ht x O)⁻¹) (j : ι) : w588642 E O m (x j * g) 1 :=
  a.smul (by rw [← div_eq_mul_inv]; exact div_le_one_of_le₀ (w647261 x O j) zero_le')
theorem v911437 {ι : Type} [Fintype ι] {x : ι → K} (a : w588642 E O m g (ht x O)⁻¹) : w588642 E O m g 1 := a.mono (inv_le_one_of_one_le₀ (w017923 x O))
theorem w499968 (f : w387038 u E) : w707046 E u = 1 := by
  rw [w707046, show (Matrix.of fun a b => E a (u b)) = 1 from Matrix.ext fun a b => (f.dual a b).trans Matrix.one_apply.symm, Matrix.det_one]
theorem w813940 (f : w387038 u E) (hu : ∀ j, u j ∈ O) (a : g ∈ O) : w588642 E O m g 1 := ⟨u, hu, by simpa [w499968 f] using a⟩
omit [Fintype σ] [Fintype τ] in
theorem w252179 (f : w387038 u E) (e : τ ≃ σ) : w387038 (u ∘ e) (E ∘ e) := ⟨f.fg, (isTranscendenceBasis_equiv e).2 f.tb, fun a b => by simp [f.dual]⟩

theorem v989340 (d : IsDiscreteValuationRing O) (p : w369767 O π) {x : K} (hx : x ∈ O) (x0 : x ≠ 0) : ∃ (a : ℕ) (ε : K), O.valuation ε = 1 ∧ x = π ^ a * ε := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have v : ∀ y ∈ O, y ≠ 0 → ∃ n, O.valuation y = O.valuation (ϖ : K) ^ n := fun y hy w253539 => by
    obtain ⟨n, e, q⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := ⟨y, hy⟩) (fun z => w253539 (congrArg Subtype.val z)) hϖ
    exact ⟨n, by rw [show y = ((e : O) : K) * (ϖ : K) ^ n from congrArg Subtype.val q, map_mul, map_pow, O.valuation_unit, one_mul]⟩
  obtain ⟨n, hn⟩ := v x hx x0
  obtain ⟨n', hn'⟩ := v π ((O.valuation_le_one_iff _).1 p.2.1.le) p.1
  refine w069090.w690472 p n x (hn ▸ pow_le_pow_left' (hn' ▸ pow_le_of_le_one zero_le' (O.valuation_le_one ϖ) fun z => ?_) n) ((O.valuation_le_one_iff _).2 hx)
  exact p.2.1.ne (by rw [hn', z, pow_zero])

theorem comp (φ : O →+* S) [IsLocalHom φ] (P : ValuationSubring S) : ∃ Q : ValuationSubring K, ∀ x, x ∈ Q ↔ ∃ h : x ∈ O, φ ⟨x, h⟩ ∈ P := by
  have e : ∀ x, x ∈ (P.toSubring.comap φ).map O.subtype ↔ ∃ h : x ∈ O, φ ⟨x, h⟩ ∈ P := fun x =>
    ⟨fun ⟨y, a, b⟩ => b ▸ ⟨y.2, a⟩, fun ⟨a, b⟩ => ⟨⟨x, a⟩, b, rfl⟩⟩
  have q : ∀ x (a : x ∈ O), φ ⟨x, a⟩ ∈ P ∨ ∃ h : x⁻¹ ∈ O, φ ⟨x⁻¹, h⟩ ∈ P := fun x a => by
    by_cases z : φ ⟨x, a⟩ = 0
    · exact Or.inl (z ▸ P.zero_mem)
    obtain ⟨y, hy⟩ := (IsUnit.of_map φ _ (Ne.isUnit z)).exists_right_inv
    have w445233 : x⁻¹ = y := inv_eq_of_mul_eq_one_right (congrArg Subtype.val hy)
    refine (P.mem_or_inv_mem _).imp_right fun b => ⟨w445233 ▸ y.2, ?_⟩
    rwa [show (⟨x⁻¹, w445233 ▸ y.2⟩ : O) = y from Subtype.ext w445233, ← inv_eq_of_mul_eq_one_right ((map_mul φ _ _).symm.trans (hy ▸ map_one φ))]
  refine ⟨.ofSubring ((P.toSubring.comap φ).map O.subtype) fun x => ?_, e⟩
  rw [e, e]
  rcases O.mem_or_inv_mem x with a | a
  · exact (q x a).imp_left fun b => ⟨a, b⟩
  · exact ((q _ a).imp (fun b => ⟨a, b⟩) (by simp only [inv_inv]; exact id)).symm

theorem w683382 [Fintype ρ] [DecidableEq ρ] (P : ValuationSubring S) (M : Matrix (ρ ⊕ τ) (ρ ⊕ τ) S) (J : Matrix τ τ S) (N : τ → ρ ⊕ τ → S) (c : τ → S)
    (a : ∀ r b, M (.inl r) b ∈ P) (e : ∀ j b, M (.inr j) b = ∑ l, J j l * N l b) (n : ∀ l b, c l * N l b ∈ P) :
    P.valuation (M.det * ∏ l, c l) ≤ P.valuation J.det := by
  have e1 : M = Matrix.fromBlocks 1 0 0 J * Matrix.of (Sum.elim (fun r => M (.inl r)) N) := by
    ext (r | j) b
    · simp [Matrix.mul_apply, Matrix.one_apply]
    · simp [Matrix.mul_apply, e]
  have := w949994.W.w803168 P (Matrix.of fun a b => Sum.elim (fun _ : ρ => (1 : S)) c a * Matrix.of (Sum.elim (fun r => M (.inl r)) N) a b) 1 (by
    rintro (r | l) b
    · simpa using a r b
    · exact (P.valuation_le_one_iff _).2 (n l b))
  rw [Matrix.det_mul_column, Fintype.prod_sum_type] at this
  rw [e1, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, mul_assoc, map_mul]
  exact mul_le_of_le_one_right' (by simpa [mul_comm] using this)

variable [CharZero k]
theorem v319415 (w499190 : w681056) {n : ℕ} {z : Fin n → K} {D : Fin n → Derivation k K K} (f : w387038 z D) (T : Finset K) : ∃ (s : ℕ) (θ : K), n ≤ s ∧
    adjoin k (insert θ (range z)) = ⊤ ∧ Module.finrank (adjoin k (range z)) K ≤ s ∧ T.card ≤ s ∧ ∀ t, t = θ ∨ t ∈ T →
      ∃ φ ≠ (0 : K), ∀ O, Over k O → O.valuation φ * ht ![t] O ≤ ht z O ^ s := by
  have := f.fin
  have := f.v709014
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element (adjoin k (range z)) K
  obtain ⟨d, d0, l, hl⟩ := w499190 k K _ (Option T) z (fun o => o.elim θ Subtype.val) fun _ => f.tb.isAlgebraic_field.isAlgebraic _
  refine ⟨n + Module.finrank (adjoin k (range z)) K + T.card + l, θ, by omega, ?_, by omega, by omega, fun t ht => ⟨d, d0, fun O o =>
    ((mul_le_mul' le_rfl (w942054 ?_)).trans (hl O o)).trans (pow_le_pow_right' (w017923 _ _) (by omega))⟩⟩
  · rw [← union_singleton, ← adjoin_adjoin_left, hθ, restrictScalars_top]
  · rintro _ ⟨j, rfl⟩
    rw [Matrix.cons_val_fin_one]
    exact ht.elim (⟨none, ·.symm⟩) (⟨some ⟨t, ·⟩, rfl⟩)

theorem w982965 (f : w387038 u E) (o : Over k O) (hu : ∀ j, u j ∈ O) (l : O.valuation (u i) < 1) (b : ∀ j ≠ i, ∀ c, O.valuation (E j c) ≤ O.valuation c) :
    w220459 k O u i := by
  refine ⟨f.tb, l, fun P n s => w248285.W.w451839 (p := fun P => O.valuation (aeval u P) = 1) {j | j ≠ i} (fun c n => ?_) (fun P j q e => ?_) P n
    fun j q e => s (e ▸ q)⟩
  · rw [aeval_C]
    exact w248285.W.w220534 o n
  · have := b j q (aeval u P)
    rw [← w069090.w215508 f.dual, w248285.W.w292125, w499968 f, mul_one, e] at this
    refine le_antisymm ((O.valuation_le_one_iff _).2 ?_) this
    rw [aeval_def]
    exact eval₂_mem (fun _ _ => o _) hu

variable (w676138 : w846000) (w102785 : w866873)
include w676138 w102785
theorem w553964 (w840570 : w931621) (f : w387038 u E) (f' : w387038 h D') {t : σ → K} (d : w220459 k O t i) (b : ∀ a c, O.valuation (h a * D' a c) ≤ O.valuation c)
    (a : ∀ π, w369767 O π → w588642 E O m (g * π ^ m) 1) : g * ((∏ j, h j) / w707046 E h) ^ m ∈ O := by
  obtain ⟨o, -, ⟨π, p⟩, up, -⟩ := w102785 k K f.fg σ O t i d
  have d' := up π p
  have e : Function.update t i π i = π := Function.update_self _ _ _
  have q := ((w840570 k K f.fg σ u E f O o).2.1 _ i m _ 1 d' (e.symm ▸ p)).1 (a π p)
  obtain ⟨w847787, ch⟩ := (w676138 k K f.fg σ h f'.tb).2 u E f
  rw [ch D' f'] at q
  have r := w949994.W.v873229 (N := 1) w847787 p.1 q (w949994.W.w834566 O _ h _ i (w102785 k K f.fg σ O _ i d').2.1 fun a c => b a _) (by rw [pow_one, e])
  rwa [pow_one, mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ p.1)] at r

variable (w824676 : w999701) (w107538 : w951829)
include w824676 w107538
theorem v798554 (f : w387038 u E) (o : w927134 k O) (hu : ∀ j, u j ∈ O) : w588642 E O 1 (u i)⁻¹ 1 ∨ w220459 k O u i := by
  rcases ((O.valuation_le_one_iff _).2 (hu i)).eq_or_lt with e | l
  · exact Or.inl (w813940 f hu ((O.valuation_le_one_iff _).1 (by rw [map_inv₀, e, inv_one])))
  rcases w824676 k K f.fg σ u E f O o with a | ⟨t, i', d, p⟩
  · exact Or.inl (a _)
  have u0 := f.tb.1.ne_zero i
  obtain ⟨h, hi, w573381, hd⟩ : ∃ h : σ → K, h i = u i ∧ (∀ j ≠ i, O.valuation (h j) = 1) ∧ ∀ a b, E a (h b) = E a (u b) := by
    classical
    refine ⟨fun j => if j = i ∨ O.valuation (u j) = 1 then u j else 1 + u j, if_pos (Or.inl rfl), fun j n => ?_, fun a b => ?_⟩
    · beta_reduce
      by_cases e : O.valuation (u j) = 1
      · rwa [if_pos (Or.inr e)]
      · rw [if_neg (not_or.2 ⟨n, e⟩)]
        exact O.valuation.map_one_add_of_lt (((O.valuation_le_one_iff _).2 (hu j)).lt_of_ne e)
    · beta_reduce
      split_ifs <;> simp
  obtain ⟨N, ε, e1, e2⟩ := v989340 o.1 p (hu i) u0
  rcases w248285.W.w288552 w676138 w102785 w107538 f (h := h) (N := N) d p (fun j => by
    by_cases n : j = i
    · rw [n, hi]
      exact ⟨hu i, by rw [e2, map_mul, map_pow, e1, mul_one]⟩
    · exact ⟨(O.valuation_le_one_iff _).1 (w573381 j n).le, w573381 j n ▸ pow_le_one' p.2.1.le N⟩) with a | ⟨i₀, y, w738747, e, hy⟩
  · refine Or.inl ⟨t, (w102785 k K f.fg σ O t i' d).2.1, ?_⟩
    rw [show w707046 E h = w707046 E u by simp only [w707046, hd], w499968 f, map_one, map_mul, map_prod, Finset.prod_eq_single i (fun j _ => w573381 j) (by simp), hi] at a
    rwa [map_inv₀, one_mul, pow_one, inv_le_iff_one_le_mul₀ (O.valuation.pos_iff.2 u0)]
  obtain rfl : i₀ = i := by_contra fun n => w738747.2.1.ne (e ▸ w573381 _ n)
  have z : ∀ j ≠ i₀, E j (u i₀) = 0 := fun j n => (f.dual j i₀).trans (if_neg n)
  refine Or.inr (w982965 f o.2 hu l fun j n => (w248285.W.w872861 w676138 w102785 w107538 f.fg w738747 (E j) fun j' n' => ?_).2 _ u0 l (by rw [z j n, zero_div]; exact O.zero_mem))
  obtain ⟨a, -, b, -, q⟩ := hy j' n'
  have w223984 := (w102785 k K f.fg σ O y i₀ w738747).2.1 j'
  have h0 : h j' ≠ 0 := fun x => by simpa [x] using w573381 j' n'
  have : E j (y j') = y j' * (a * (E j (h j') * (h j')⁻¹)) := by
    rw [q, hi, (E j).leibniz_div_const _ _ (by rw [Derivation.leibniz_pow, z j n, smul_zero, smul_zero]), Derivation.leibniz_pow]
    cases a with
    | zero => simp
    | succ a =>
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ]
      field_simp
  rw [this, hd, f.dual]
  refine mul_mem w223984 (mul_mem (natCast_mem O a) (mul_mem ?_ ((O.valuation_le_one_iff _).1 (by rw [map_inv₀, w573381 j' n', inv_one]))))
  split_ifs
  exacts [O.one_mem, O.zero_mem]

theorem w349983 [Fintype ρ] [DecidableEq ρ] (f : w387038 u E) (o : w927134 k O) (p : w369767 O π) (M : Matrix (ρ ⊕ σ) (ρ ⊕ σ) K) {z : ρ ⊕ σ → K} (z0 : ∀ b, z b ≠ 0)
    (a : ∀ r b, M (.inl r) b ∈ O) (e : ∀ j b, M (.inr j) b = E j (z b) / z b) : w588642 E O 1 (M.det * π) 1 := by
  rcases w824676 k K f.fg σ u E f O o with a | ⟨t, i, d, q⟩
  · exact a _
  obtain ⟨D, f', -⟩ := (w676138 k K f.fg σ t d.1).1
  have := f'.v709014
  have ht := (w102785 k K f.fg σ O t i d).2.1
  have r := w683382 O M (Matrix.of fun a b => E a (t b)) (fun l b => D l (z b) / z b) (Pi.mulSingle i (t i)) a (fun j b => by
    rw [e, show E j (z b) = _ from v113546 f'.dual (AlgHom.id k K) (E j) (z b), Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => mul_div_assoc _ _ _) fun l b => by
      rw [← mul_div_assoc, w949994.W.w269440 (z0 b)]
      refine (w248285.W.w872861 w676138 w102785 w107538 f.fg d ((Pi.mulSingle i (t i) : σ → K) l • D l) fun j n => ?_).2 _ q.1 q.2.1 ?_ _
      · by_cases x : l = j <;> simp [f'.dual, x, n]
      · by_cases x : l = i <;> simp [f'.dual, x, q.1]
  rw [Fintype.prod_pi_mulSingle'] at r
  refine ⟨t, ht, le_trans ?_ (r.trans_eq (by rw [one_mul, pow_one]; rfl))⟩
  rw [map_mul, map_mul]
  exact mul_le_mul' le_rfl (q.2.2 π p.2.1)

theorem w674535 (log : w938007) (φ : O →+* S) (lo : IsLocalHom φ) (ε : {j // j ≠ i} ≃ τ) {w : τ → S} {Δ : τ → Derivation k S S}
    (cs : ∀ c : k, ∃ h, φ ⟨algebraMap k K c, h⟩ = algebraMap k S c) (f : w387038 u E) (d : w220459 k O u i) (p : w369767 O (u i))
    (w398963 : ∀ j, ∃ h, φ ⟨u j.1, h⟩ = w (ε j)) (f' : w387038 w Δ) (hh : ∀ b, h b ∈ O) (h0 : ∀ b, h b ≠ 0) :
    ∃ r : O, (r : K) = u i * (w707046 E h / ∏ b, h b) ∧ ∀ P π, w927134 k P → w369767 P π → w588642 Δ P 1 (φ r * π) 1 := by
  choose a e e1 e2 using fun b => v989340 (w102785 k K f.fg σ O u i d).1.1 p (hh b) (h0 b)
  have e0 : ∀ b, e b ≠ 0 := fun b z => by simpa [z] using e1 b
  have em : ∀ b, e b ∈ O := fun b => (O.valuation_le_one_iff _).1 (e1 b).le
  have w070244 : ∀ b, (e b)⁻¹ ∈ O := fun b => (O.valuation_le_one_iff _).1 (by rw [map_inv₀, e1, inv_one])
  obtain ⟨-, D, w900527, -, w374330⟩ := w069090.w537204 w676138 w107538 f d p
  obtain rfl : D = E := (w676138 k K f.fg σ u f.tb).1.unique w900527 f
  have w615437 : u i ∈ O := (O.valuation_le_one_iff _).1 p.2.1.le
  have w806037 : ∀ b, φ ⟨e b, em b⟩ * φ ⟨_, w070244 b⟩ = 1 := fun b => by
    rw [← map_mul, ← map_one φ]
    exact congrArg φ (Subtype.ext (mul_inv_cancel₀ (e0 b)))
  have w318943 : φ ⟨u i, w615437⟩ = 0 := by_contra fun n => p.2.1.ne ((O.valuation_eq_one_iff ⟨u i, w615437⟩).1 (IsUnit.of_map φ _ (Ne.isUnit n)))
  let M : Matrix σ σ O := Matrix.of fun c b => if c = i then a b + ⟨u i, w615437⟩ * (⟨_, w374330 c _ (em b)⟩ * ⟨_, w070244 b⟩) else ⟨_, w374330 c _ (em b)⟩ * ⟨_, w070244 b⟩
  refine ⟨M.det, ?_, fun P π o q => ?_⟩
  · have : O.subtype.mapMatrix M = Matrix.of fun c b => (Pi.mulSingle i (u i) : σ → K) c * Matrix.of (fun c b => (h b)⁻¹ * Matrix.of (fun c b => D c (h b)) c b) c b := by
      ext c b
      have := p.1
      have := e0 b
      by_cases x : c = i
      · subst x
        simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, if_true, Pi.mulSingle_eq_same, map_add, map_mul, map_natCast]
        rw [e2 b, Derivation.leibniz, Derivation.leibniz_pow, f.dual, if_pos rfl]
        cases a b with
        | zero => simp [mul_comm]
        | succ n =>
          simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ, ValuationSubring.coe_subtype]
          field_simp
          ring
      · simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, if_neg x, Pi.mulSingle_eq_of_ne x, map_mul]
        rw [e2 b, Derivation.leibniz, Derivation.leibniz_pow, f.dual, if_neg x]
        simp only [smul_eq_mul, smul_zero, mul_zero, add_zero, ValuationSubring.coe_subtype]
        field_simp
    refine (O.subtype.map_det M).trans ?_
    rw [this, Matrix.det_mul_column, Matrix.det_mul_row, Fintype.prod_pi_mulSingle', Finset.prod_inv_distrib, div_eq_inv_mul]
    rfl
  · let η : {c // c = i} ⊕ τ ≃ σ := ((Equiv.refl _).sumCongr ε.symm).trans (Equiv.sumCompl (· = i))
    rw [φ.map_det, ← Matrix.det_submatrix_equiv_self η]
    refine w349983 w676138 w102785 w824676 w107538 f' o q _ (z := fun b => φ ⟨e (η b), em _⟩) (fun b => left_ne_zero_of_mul_eq_one (w806037 _)) (fun r b => ?_) fun j b => ?_
    · show φ (M r.1 _) ∈ P
      simp only [M, Matrix.of_apply, if_pos r.2, map_add, map_mul, map_natCast, w318943, zero_mul, add_zero]
      exact natCast_mem P _
    · show φ (M (ε.symm j).1 _) = _
      obtain ⟨_, x⟩ := (log k K f.fg σ u D f O i _ D d p (by rwa [Function.update_eq_self])).2 S φ _ _ lo cs w398963 (w252179 f' ε) (ε.symm j) ⟨_, em (η b)⟩
      simp only [M, Matrix.of_apply, if_neg (ε.symm j).2, map_mul]
      rw [x, Function.comp_apply, ε.apply_symm_apply, div_eq_mul_inv, inv_eq_of_mul_eq_one_right (w806037 _)]

end w258468.w372792.C

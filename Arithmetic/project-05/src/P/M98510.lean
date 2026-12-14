import P.M18722
import P.M68268
import P.M25856
import P.M59292
import P.M88681
import P.M11068
import P.M67294
import P.M22267

namespace w595962.v531393

open Matrix w826873

open w588922 Module in
theorem v343273 : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E N,
    Fintype.card κ ≤ N → v431334 j E → w715752 (blockDiagonal fun _ : Fin 4 => j) N →
    w687449 j E (w404639 N) := by
  intro κ _ _ j E N hN h hF T hT
  obtain ⟨_, hs⟩ := h.w106821
  let i : w731685 j →ₗ[ℤ] Matrix κ κ ℤ := (w731685 j).subtype.toAddMonoidHom.toIntLinearMap
  have hi : Function.Injective i := Subtype.val_injective
  have : Module.Finite ℤ (w731685 j) := .of_injective i hi
  have : Module.IsTorsionFree ℤ (w731685 j) := hi.moduleIsTorsionFree i (map_smul i)
  obtain ⟨n, hn, hx⟩ := (hF.w862350 h hs).w385762 (h.w630945 hs) (by simpa using hN)
    ((LinearMap.finrank_le_finrank_of_injective hi).trans (by
      rw [finrank_matrix, finrank_self, mul_one, sq]
      exact Nat.mul_le_mul hN hN)) ⟨T, hT⟩
  refine ⟨n, hn, ?_⟩
  have := AddSubgroup.mem_map_of_mem (w731685 j).subtype.toAddMonoidHom hx
  rw [AddMonoidHom.map_closure] at this
  refine AddSubgroup.closure_mono ?_ this
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y.2, le_of_eq_of_le ?_ hy⟩
  change (y.1 * (E⁻¹ * y.1ᵀ * E)).trace = ((star y).1 * y.1).trace
  rw [mul_assoc, ← hs, nonsing_inv_mul_cancel_left _ _ h.w650114, trace_mul_comm]

theorem v259879 : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E t,
    Fintype.card κ ≤ t → v431334 j E → w687449 j E t → ∀ e ∈ w731685 j, e * e = e →
      w350330 j e (w332908 (t * t)).factorial := by
  intro κ _ _ j E t hκ hE hS e he w221971
  obtain ⟨F, adjoint, norm⟩ := hE.w919438
  have w952553 : F.w179268 (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀,
      (AddSubgroup.mem_map_iff_mem (f := (w731685 j).subtype.toAddMonoidHom)
      Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_),
      rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans
      (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨r, x, w, hx, hw⟩ := w952553.w303876
    (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) (e := ⟨e, he⟩) (Subtype.ext w221971)
  have key : (w : Matrix κ κ ℤ) * E⁻¹ * ∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k =
      (w332908 (t * t)).factorial • e := by
    rw [mul_assoc, Finset.mul_sum]
    simpa only [Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul,
      adjoint, mul_assoc]
      using congrArg Subtype.val hw
  refine ⟨∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k, ?_, ?_, ?_, fun v y hy =>
    ⟨((w : Matrix κ κ ℤ) * E⁻¹) *ᵥ y, ?_⟩⟩
  · simp [transpose_sum, hE.alternating, mul_assoc]
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by
      rw [mul_assoc, show _ * e = _ from congrArg Subtype.val (hx k)]
  · change (jᵀ * (Int.castRingHom ℝ).mapMatrix _).PosSemidef
    rw [map_sum, Finset.mul_sum]
    refine posSemidef_sum _ fun k _ => ?_
    have c : j * _ = _ * j := (x k).2 j rfl
    convert hE.positive.posSemidef.conjTranspose_mul_mul_same ((Int.castRingHom ℝ).mapMatrix
      (x k : Matrix κ κ ℤ))
      using 1
    rw [map_mul, map_mul, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc,
      ← mul_assoc,
      ← transpose_mul, c, transpose_mul]
    rfl
  · have c := congrArg (fun A => (Int.castRingHom ℝ).mapMatrix A *ᵥ v) key
    simp only [map_mul _ (_ * _), map_nsmul, ← mulVec_mulVec, smul_mulVec] at c
    refine c.symm.trans (funext fun i => ?_)
    rw [show (Int.castRingHom ℝ).mapMatrix _ *ᵥ v = _ from hy]
    exact ((Int.castRingHom ℝ).map_mulVec _ y i).symm

section
open Polynomial Finset

theorem w805025 : ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (h : Matrix κ κ ℤ) (P : Matrix κ κ ℝ) (t : ℕ), Fintype.card κ ≤ t → P.PosDef →
    (P * h.map ((↑) : ℤ → ℝ)).PosDef → h.trace ≤ t → ∃ (r : ℕ) (q : Fin r → ℤ[X]),
      r ≤ (w081561 t).factorial ∧
      ∑ i, aeval h (q i) * h * aeval h (q i) = (w081561 t).factorial ^ 2 • 1 := by
  intro κ _ _ h P t hκ hP hh ht
  unfold w081561
  obtain ⟨l, hl, hχ, tr⟩ := w463707 hP hh
  obtain ⟨n, c, E, O, hE, hO, dvd, sc, v⟩ := w970788 hl hχ
  have lt (i) : l i ≤ t :=
    (single_le_sum (fun j _ => (hl j).le) (mem_univ i)).trans (tr.ge.trans (by exact_mod_cast ht))
  have w236842 (x : ℝ) (p : 0 < x) (q : x ≤ t + 1) : ∏ i, (x + l i) ≤ ((2 * t + 1) ^ t : ℕ) := by
    refine (prod_le_prod₀ (fun i _ => (add_pos p (hl i)).le) fun i _ =>
      add_le_add q (lt i)).trans ?_
    rw [prod_const, card_univ]
    exact_mod_cast (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hκ)
  obtain ⟨D, u, D₀, hD, a, ha⟩ :=
    w765369 (E := E) (B := (2 * t + 1) ^ t) hχ fun i => by
    obtain ⟨b, hb⟩ := dvd
    have z : aeval (l i) h.charpoly = 0 := by
      rw [← eval_map_algebraMap, hχ, eval_prod]
      exact prod_eq_zero (mem_univ i) (by simp)
    have e := congrArg (aeval (l i)) hb
    have f := v (l i)
    rw [map_mul, z, zero_mul, map_sub] at e
    rw [map_add] at f
    have := prod_pos fun j (_ : j ∈ univ) => add_pos (hl i) (hl j)
    constructor <;> linarith [w236842 _ (hl i) ((lt i).trans (by linarith))]
  have B₀ : 0 < (2 * t + 1) ^ t := by positivity
  obtain ⟨m, hm⟩ :=
    Nat.dvd_factorial D₀ (hD.trans (Nat.pow_le_pow_right B₀ (hκ.trans (Nat.le_add_right t 2))))
  let w (x : range n × range n) : ℕ :=
    (if Even x.1.1 then c x.1 else 0) * if Even x.2.1 then 0 else c x.2
  let q (j : Σ x, Fin (w x)) : ℤ[X] := (m : ℤ[X]) * u * X ^ ((j.1.1.1 + j.1.2.1) / 2)
  have e : ∑ j, q j * X * q j = ((m : ℤ[X]) * u) ^ 2 * (E * O) := by
    rw [Fintype.sum_sigma, hE, hO, ← sum_coe_sort (range n), ← sum_coe_sort (range n), sum_mul_sum,
      ← Fintype.sum_prod_type', mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [q, sum_const, card_univ, Fintype.card_fin, w]
    split_ifs with e₁ e₂ e₂
    · simp
    · obtain ⟨i, hi⟩ := e₁.add_odd (Nat.not_even_iff_odd.1 e₂)
      rw [smul_mul_smul_comm, ← pow_add, hi, show (2 * i + 1) / 2 = i by omega, mul_smul_comm]
      congr 1
      ring
    all_goals simp
  refine ⟨_, q ∘ (Fintype.equivFin _).symm, le_trans ?_ (Nat.self_le_factorial _), ?_⟩
  · have s : ∑ k ∈ range n, c k ≤ (2 * t + 1) ^ t :=
      Nat.cast_le (α := ℝ).1 (sc.trans_le (w236842 1 one_pos (by linarith [t.cast_nonneg (α := ℝ)])))
    rw [Fintype.card_sigma]
    refine (sum_le_sum (g := fun x : range n × range n => c x.1 * c x.2) fun x _ => ?_).trans ?_
    · rw [Fintype.card_fin]
      exact Nat.mul_le_mul (by split_ifs <;> simp) (by split_ifs <;> simp)
    · rw [Fintype.sum_prod_type' (f := fun x y : range n => c x * c y), ← sum_mul_sum, sum_coe_sort,
        ← sq]
      exact (Nat.pow_le_pow_left s 2).trans (Nat.pow_le_pow_right B₀ (Nat.le_add_left 2 t))
  · obtain ⟨b, hb⟩ := dvd
    have f : ∑ j, q j * X * q j = ((D * m : ℕ) : ℤ[X]) ^ 2 +
        h.charpoly * ((m : ℤ[X]) ^ 2 * (a * (E * u + D) - u ^ 2 * E * b)) := by
      rw [e]
      push_cast
      linear_combination (m : ℤ[X]) ^ 2 * (E * u + D) * ha - (m : ℤ[X]) ^ 2 * u ^ 2 * E * hb
    have := congrArg (aeval h) f
    rw [map_add, map_mul, aeval_self_charpoly, zero_mul, add_zero, map_sum, map_pow,
      map_natCast] at this
    simp only [map_mul (aeval h) _ (q _), map_mul (aeval h) (q _), aeval_X] at this
    rw [hm, nsmul_eq_mul, mul_one, Nat.cast_pow, ← this]
    exact Equiv.sum_comp (Fintype.equivFin _).symm fun j => aeval h (q j) * h * aeval h (q j)

end

section
open Polynomial

theorem w283376 : ∀ (g h t : ℕ) (Λ : AddSubgroup (Fin g → ℂ))
    (W : Matrix (Fin h) (Fin h) ℂ) j Ω, 2 * h ≤ t → w957564 Λ W → w836993 (w382696 W) j →
    w687449 j (-J (Fin h) ℤ) t → w041200 Λ Ω t.factorial →
      w725534 Ω W (w591203 t).factorial := by
  have w982799 := w805025
  unfold w591203
  generalize w081561 = H at w982799 ⊢
  rintro g h t Λ W j' Ω ht ⟨hW, M, Q, w762839, hQ, hM⟩ p' span ⟨w976298, N, N₀, h₁, h₂⟩
  obtain ⟨j, p, pr⟩ := w974556 w976298
  obtain ⟨j'', p'', w634831⟩ := w974556 hW
  obtain rfl : j' = j'' := p'.v193183 (p'.1.trans p''.1.symm)
  have le : g ≤ h := by simpa [w762839] using (rank_mul_le_left Q M).trans (rank_le_width Q)
  have card : Fintype.card (Fin g ⊕ Fin g) ≤ t := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have card' : Fintype.card (Fin h ⊕ Fin h) ≤ t := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have u : IsUnit N.det := isUnit_iff_ne_zero.2 N₀
  obtain ⟨A, hA, w053395⟩ :=
    w836993.w227578 p' p (T := N⁻¹ * Q) fun m => w030019.1 (h₁ _ (by
    rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u]
    exact hQ _ (w030019.2 ⟨m, rfl⟩)))
  obtain ⟨B, hB, w635617⟩ :=
    w836993.w227578 p p' (T := M * (t.factorial • N)) fun m => w030019.1 (by
    rw [← mulVec_mulVec, smul_mulVec]
    exact (hM _).1 (h₂ _ (w030019.2 ⟨m, rfl⟩)))
  obtain ⟨r, hr, a, ha, short, free⟩ := pr.w124169 w634831 (v431334.w923518 w634831 card' span)
    (Nat.factorial_ne_zero _) t.factorial_ne_zero (Nat.mul_le_mul card card') w053395 w635617
      (w836993.w107785 p (by
      have c : (t.factorial • (1 : Matrix (v589840 g) (v589840 g) ℤ)).map ((↑) : ℤ →
        ℂ) = t.factorial • 1 :=
        (map_nsmul (Int.castRingHom ℂ).mapMatrix _ 1).trans (by rw [map_one])
      rw [w357599, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, c, ← Matrix.mul_assoc,
        Matrix.mul_assoc N⁻¹,
        ← Matrix.mul_assoc Q, w762839, Matrix.one_mul, Matrix.mul_smul, nonsing_inv_mul _ u,
          Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]))
  obtain ⟨r', q, hr', hq⟩ := w982799 _ _ _ (w527513 t) (card.trans le_add_self) pr.positive
    (pr.v855592 w634831 ha free) (by
      rw [trace_sum, w527513]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => short i).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact_mod_cast le_add_right (Nat.mul_le_mul_right _ hr))
  have mem : ∑ i, (-J (Fin g) ℤ)⁻¹ * (a i)ᵀ * -J (Fin h) ℤ * a i ∈ w731685 j := w610503.1
    (sum_mem fun i _ => w660603 (pr.w181385 w634831 (ha i)) (ha i))
  have pull := pr.w937756 w634831.alternating a rfl
  generalize ∑ i, (-J (Fin g) ℤ)⁻¹ * (a i)ᵀ * -J (Fin h) ℤ * a i = s at hq mem pull
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial (le_self_add (a := H (w527513 t)) (b := t * t))
  let Φ (x : Fin r' × Fin r) := c • (a x.2 * aeval s (q x.1))
  choose T hT using fun x =>
    p.w848485 p' (a := Φ x) (nsmul_mem (w660603 (ha _)
    (w610503.2 (by
      rw [aeval_eq_sum_range]
      exact sum_mem fun i _ => zsmul_mem (pow_mem mem i) _))) c)
  refine ⟨r' * r, (Nat.mul_le_mul hr' (hr.trans (Nat.self_le_factorial _))).trans
    (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)),
    T ∘ finProdFinEquiv.symm, Φ ∘ finProdFinEquiv.symm, fun i => hT _,
    (finProdFinEquiv.symm.sum_comp fun x => (Φ x)ᵀ * J (Fin h) ℤ * Φ x).trans ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Finset.sum_neg_distrib, neg_inj] at pull
  simp only [Φ, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← Finset.smul_sum, pull,
    ← Finset.mul_sum, hq, hc,
    mul_one, smul_smul]
  congr 1
  ring

end

section

theorem w447356 : ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
    [Fintype G] (j : Matrix κ κ ℝ) (α : G →* RingAut (w731685 j)) (E : G → Matrix κ κ ℤ) (t : ℕ),
      Fintype.card κ ≤ t →
    Fintype.card G ≤ t → w071226 j t.factorial → (∀ s, w223412 j (E s) t.factorial) →
    (∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) →
    (∀ γ s u (a b : w731685 j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
      E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) →
    ∃ (r : ℕ) (y : Fin r → w731685 j),
      w223412 j (∑ k, ∑ s, (α s (y k) : Matrix κ κ ℤ)ᵀ * E s * α s (y k))
        (w157836 t).factorial := by
  intro κ G _ _ _ _ j α E t hκ hG dual hE tr move
  unfold w157836
  classical
  have k₀ := t.factorial_ne_zero
  have G₀ : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  obtain ⟨L, hL⟩ := w400401 (α := α) hE k₀
  obtain ⟨F, adjoint, inner⟩ := w261796 hE k₀ tr move
  have dim : Module.finrank ℝ (EuclideanSpace ℝ ((G × κ) × G × κ)) ≤ t * t * (t * t) := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod]
    gcongr
  have w952553 : F.w179268 (w179816 t) := fun A => by
    obtain ⟨n, n₀, hn⟩ := w664799 dim v415492.v846831 (by
      positivity) (w326537 inner hL dual) A
    refine ⟨n, n₀, AddSubgroup.closure_mono (fun b hb => ?_) hn⟩
    refine LE.le.trans (α := ℝ) hb (Nat.cast_le.2 (le_add_right ?_))
    gcongr
  have hε : ∀ s u, (L 1).1 s u = t.factorial • 1 := fun s u => by rw [hL, Pi.one_apply, map_one]
  obtain ⟨r, x, w, hx, hw⟩ :=
    w952553.w460251 (dim.trans (le_add_left le_self_add))
    (mul_ne_zero G₀ k₀) (le_add_left (le_add_left (Nat.mul_le_mul_right _ hG))) (e := L 1)
    (Subtype.ext (Matrix.ext fun s u => by
      rw [Subring.coe_mul, mul_apply, AddSubmonoidClass.coe_nsmul, Matrix.smul_apply]
      simp [hε, mul_assoc]))
  obtain ⟨X, key⟩ := w265929 hE k₀ hε (fun i => adjoint (x i)) hx hw
  exact ⟨r, fun i => (x i).1 1 1, w998869 hE (by positivity) key⟩

end

theorem w126050 : ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
    (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ w200342) (χ : G →* w200342) (E : Matrix κ κ ℤ)
      (t : ℕ),
    Fintype.card κ ≤ t → w071226 j t.factorial → w223412 j E t.factorial →
      w130651 j ρ χ E →
    (∀ s a, v551114 j j a → ∃ a', v551114 j j a' ∧ w290905 (ρ s) (ρ s) a a') →
    ∃ E', w223412 j E' (w249687 t).factorial ∧ ∀ s,
      w403993 (ρ s) (χ s) E' E' := by
  have h := w447356
  unfold w249687
  generalize w157836 = H at h ⊢
  intro κ G _ _ _ j ρ χ E t hκ dual w455305 ⟨conj, keep⟩ lin
  obtain ⟨α, hα⟩ := w407904 lin
  choose F alt pos conj using conj
  have hF s := w345394.1 (conj s)
  have trace (s a) : (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace := by
    refine sub_eq_zero.1 (zero_dvd_iff.1 (w200342.v375454 (Dvd.intro 0 ?_)))
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : w200342) = (X.map (↑)).trace := by
      simp [Matrix.trace]
    rw [Int.cast_sub, t, t, hα, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul,
      sub_self, mul_zero]
  have adjoint (γ s u) (a b : w731685 j) (e : F u * b = (a : Matrix κ κ ℤ)ᵀ * F s) :
      F (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * F (γ * s) := w200342.v439727 (by
    rw [w216437, w216437, transpose_map, hα, hα, hF, hF, w823653,
      w823653, ← hF, ← hF,
      ← w620895, ← w580740, ← transpose_map, ← w216437,
        ← w216437, e])
  let π : w200342 →+* ZMod 16 := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  let φ := ((π.mapMatrix.toMonoidHom.comp ρ).prod (π.toMonoidHom.comp χ)).toHomUnits
  have ker {s} (hs : s ∈ φ.ker) : π.mapMatrix (ρ s) = 1 ∧ π (χ s) = 1 :=
    Prod.ext_iff.1 (congrArg Units.val hs)
  have fix (s) {u} (hu : u ∈ φ.ker) : F (s * u) = F s := w200342.v439727 (by
    rw [hF, hF, w823653, ← w345394.1 (keep u (ker hu).1 (ker hu).2)])
  have one (u) (hu : u ∈ φ.ker) : α u = 1 :=
    (w455305.v251235 (alt 1) (pos 1) (conj 1)).w375592 t.factorial_ne_zero (trace u)
      (fun a b e => by
        simpa only [mul_one, ← fix 1 hu, one_mul] using adjoint u 1 1 a b e) fun a => by
        have := congrArg π.mapMatrix (hα u a)
        rw [map_mul, map_mul, (ker hu).1, (ker (inv_mem hu)).1, one_mul, mul_one] at this
        exact this.symm
  have inj := Units.val_injective.comp (QuotientGroup.kerLift_injective φ)
  let _ := Fintype.ofInjective _ inj
  have d := Nat.factorial_dvd_factorial (le_self_add (a := t) (b := (16 ^ t) ^ t * 16))
  let D : G ⧸ φ.ker → Matrix κ κ ℤ := Quotient.lift F fun s u e => by
    rw [← fix s (QuotientGroup.leftRel_apply.1 e), mul_inv_cancel_left]
  obtain ⟨r, y, k⟩ := h κ (G ⧸ φ.ker) j (QuotientGroup.lift _ α one) D _ (hκ.trans le_self_add)
    ((Fintype.card_le_of_injective _ inj).trans (le_add_left (by
      rw [Fintype.card_prod, ← Fintype.card_congr of, Fintype.card_fun, Fintype.card_fun, ZMod.card]
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.pow_le_pow_right (by
        decide) hκ) _).trans
        (Nat.pow_le_pow_right (by positivity) hκ))))) (dual.v873494 d)
    (by rintro ⟨s⟩; exact (w455305.v251235 (alt s) (pos s) (conj s)).v873494 d) (by
      rintro ⟨s⟩; exact trace s)
    (by rintro ⟨γ⟩ ⟨s⟩ ⟨u⟩; exact adjoint γ s u)
  refine ⟨_, k, fun γ => w345394.2 ?_⟩
  change (Int.castRingHom w200342).mapMatrix _ = w206440 ρ χ γ
    ((Int.castRingHom w200342).mapMatrix _)
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ =>
    (Fintype.sum_equiv (Equiv.mulLeft (γ : G ⧸ φ.ker)) _ _ ?_).symm
  have term (s) : ((α s (y i) : Matrix κ κ ℤ)ᵀ * F s * α s (y i)).map ((↑) : ℤ → w200342) =
      w206440 ρ χ s (((y i : Matrix κ κ ℤ).map (↑))ᵀ * E.map (↑) * (y i : Matrix κ κ ℤ).map
        (↑)) := by
    rw [w216437, w216437, transpose_map, hα, hF, w620895,
      w580740]
  rintro ⟨s⟩
  exact ((congrArg _ (term s)).trans (w823653 ρ χ γ s _).symm).trans (term (γ * s)).symm

end w595962.v531393

section

open w403962 w403962.v724242
namespace w595962.v531393

open NumberField w826873 w588922 Height

def w866604 (b n S : ℕ) : ℕ := w419404 b n (w657636 b S).factorial
  (w334599 b n S (w660788 b (w657636 b S).factorial))

structure v992012 (b n S : ℕ) : Prop where
  w692453 : w418149 b n fun F => ∀ χ, w063272 χ →
    ∃ P, w223412 F.complex P (w657636 b S).factorial ∧ ∀ s,
      w403993 (F.law s) (χ s) P P
  equations : ∀ (K : w158202) [NumberField K] (A : w440208 K),
    Module.finrank ℚ K ≤ min b n → (discr K).natAbs ≤ n →
    w205631 b n A → w811898 (w866604 b n S) (logHeight₁ · ≤ w866604 b n S) A
  w159529 : ∀ (K : w158202) [NumberField K] (A : w440208 K), 2 ≤ n →
    Module.finrank ℚ K ≤ min b n →
    (discr K).natAbs ≤ n → w205631 b n A →
      ∃ m, ∃ c : w838412 (w752377 A) (w657636 b S).factorial m,
        c.v225906 K n ∧ c.v721114 (w966917 b n S) ∧ c.w012522 A
  classes : ∀ g ≤ b, w574526 g (min b n) n (v487260 b n S)

def w758393 : Prop :=
  ∀ e C, w313156.w299671 e C → ∀ b n E, w072227 e C b ≤ E →
    v992012 b n (w385343 b n E)

end w595962.v531393

end

section

open w403962 w403962.v050459
namespace w595962.v531393

open w826873 w588922

attribute [local irreducible] Computable

attribute [local fun_prop] w814108.w571240 w020505
    w637368
  w688893 w537898 w161433 w907116

@[fun_prop] theorem w543478 : Computable w166684 :=
  w079161.w263229 (w079161.w058024 w935250
    (w079161.w074274 .snd))

@[fun_prop] theorem w575801 : Computable w404639 := by
  unfold w404639
  fun_prop

@[fun_prop] theorem w205628 : Computable w401342 := by
  unfold w401342
  fun_prop

@[fun_prop] theorem w713218 : Computable w814108.w032286 := by
  unfold w814108.w032286
  fun_prop

@[fun_prop] theorem w061056 : Computable w194263 := by
  unfold w194263
  fun_prop

@[fun_prop] theorem w026252 : Computable w179816 := by
  unfold w179816
  fun_prop

@[fun_prop] theorem w712511 : Computable w157836 := by
  unfold w157836
  fun_prop

@[fun_prop] theorem w103139 : Computable w081561 := by
  unfold w081561
  fun_prop

@[fun_prop] theorem w119703 : Computable w710886 := by
  unfold w710886
  fun_prop

@[fun_prop] theorem w039601 : Computable w629364 := by
  unfold w629364
  fun_prop

@[fun_prop] theorem w079048 : Computable w764206 := by
  unfold w764206
  fun_prop

@[fun_prop] theorem w902700 : Computable w168538 := by
  unfold w168538
  fun_prop

@[fun_prop] theorem w792285 : Computable w596692 := by
  unfold w596692
  fun_prop

variable {α : Type} [Primcodable α] {b n S k : α → ℕ} (hb : Computable b) (hS : Computable S)
include hb hS

@[fun_prop] theorem w693525 : Computable fun a => w871670 (b a) (S a) := by
  unfold w871670
  fun_prop

@[fun_prop] theorem w292788 : Computable fun a => w100696 (b a) (S a) := by
  unfold w100696
  fun_prop

@[fun_prop] theorem w595236 : Computable fun a => w764789 (b a) (S a) := by
  unfold w764789
  fun_prop

@[fun_prop] theorem w609145 : Computable fun a => w660788 (b a) (S a) := by
  unfold w660788
  fun_prop

@[fun_prop] theorem w105223 :
    Computable fun a => w657636 (b a) (S a) := by
  unfold w657636 w249687
  fun_prop

@[fun_prop] theorem w044731 (hk : Computable k) :
    Computable fun a => w254969 (b a) (S a) (k a) := by
  unfold w254969 w591203
  fun_prop

@[fun_prop] theorem w475836 (hk : Computable k) :
    Computable fun a => w015496 (b a) (S a) (k a) := by
  simp only [w015496, ← w166684.eq_1]
  fun_prop

@[fun_prop] theorem w217756 (hk : Computable k) :
    Computable fun a => w254775 (b a) (S a) (k a) := by
  have s : ∀ m (f : ℕ → ℕ), ∑ g ∈ .range m, f g = ((List.range m).map f).sum := fun _ _ => rfl
  simp only [w254775, s]
  fun_prop

variable (hn : Computable n)
include hn

@[fun_prop] theorem w012552 : Computable fun a => w385343 (b a) (n a) (S a) := by
  simp only [w385343]
  fun_prop

@[fun_prop] theorem w773867 (hk : Computable k) :
    Computable fun a => w419404 (b a) (n a) (k a) (S a) := by
  unfold w419404
  fun_prop

@[fun_prop] theorem w857285 (hk : Computable k) :
    Computable fun a => w334599 (b a) (n a) (S a) (k a) := by
  have u : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + w710886 B := by
    fun_prop
  have v : Computable fun x : ℕ × ℕ =>
    x.2 + 3 ^ (w814108.w352827 x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by fun_prop
  have d : Computable fun a => (((16 * k a) ^ 2) ^ (2 * b a)).factorial * b a + (16 * k a) ^ 2 := by
    fun_prop
  have w : Computable fun a => w254969 (b a) (S a) (k a) + (b a + b a + 1 + k a) := by fun_prop
  simpa only [w334599] using u.comp (w079161.w598181
    (w079161.w598181 (v.comp (hn.pair d))
    (v.comp (hn.pair (w713218.comp (w079161.w598181 hb hk))))) w)

theorem w999748 : Computable fun a => w866604 (b a) (n a) (S a) := by
  unfold w866604
  fun_prop

theorem w773343 : Computable fun a => w966917 (b a) (n a) (S a) := by
  have k := w079161.w661826 (w105223 hb hS)
  have l := w609145 hb k
  have B := w857285 hb hS hn l
  have D := w079161.w598181 (w079161.w598181
    (w773867 hb B hn k)
    (w079161.w914910 (w079161.w914910 hn B)
      (w079161.w914910 (.const 2) (w079161.w889276 l (.const 2))))) B
  have u : Computable fun H => (H * H) ^ H * 2 ^ H * H ^ H + H := by fun_prop
  simpa only [w966917] using
    w079161.w598181 (u.comp (w079161.w889276 (.const 3)
      (w079161.w914910 D D))) (w079161.w598181
      (w079161.w598181 k D) D)

theorem w041307 : Computable fun a => v487260 (b a) (n a) (S a) := by
  unfold v487260
  fun_prop

end w595962.v531393

end

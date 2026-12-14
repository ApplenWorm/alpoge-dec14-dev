import P.M80866
import P.M45611
import P.M23771
import P.M92435

noncomputable section
namespace w439130.w197636
open NumberField Module TopologicalSpace w439130.V.w618655 w439130.v875870 w667230
open w439130.V.w052580 (w078076 w179014)

theorem w195268 {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (le : e ≤ e') (h : v992012 e H) : v992012 e' H :=
  ⟨h.1.trans le, h.2.trans (Nat.pow_le_pow_right two_pos le)⟩

theorem w611889 (σ : Type) [Finite σ] (e : ℕ) : {H : MvPolynomial σ ℤ | v992012 e H}.Finite := by
  classical
  have box : (Set.univ.pi fun _ : σ → Fin (e + 1) => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  have small {H : MvPolynomial σ ℤ} (hH : v992012 e H) (s : σ →₀ ℕ) : (H.coeff s).natAbs ≤ 2 ^ e := by
    by_cases hs : s ∈ H.support
    · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hs).trans hH.2
    · rw [MvPolynomial.mem_support_iff, not_not] at hs
      simp [hs]
  have low {H : MvPolynomial σ ℤ} (hH : v992012 e H) {s : σ →₀ ℕ} (hs : s ∈ H.support) (i : σ) : s i < e + 1 :=
    Nat.lt_succ_of_le
      ((MvPolynomial.monomial_le_degreeOf i hs).trans ((MvPolynomial.degreeOf_le_totalDegree H i).trans hH.1))
  refine Set.Finite.of_finite_image (f := fun H : MvPolynomial σ ℤ => fun v : σ → Fin (e + 1) =>
    H.coeff (Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ))) (box.subset ?_) ?_
  · rintro _ ⟨H, hH, rfl⟩ v -
    refine abs_le.1 ?_
    rw [← Int.natCast_natAbs]
    exact_mod_cast small hH _
  · intro H hH H' w837062 w118672
    ext s
    by_cases hs : s ∈ H.support ∨ s ∈ H'.support
    · have h := congrFun w118672 fun i => ⟨s i, hs.elim (low hH · i) (low w837062 · i)⟩
      simpa only [Fin.val_mk, Finsupp.equivFunOnFinite_symm_coe] using h
    · rw [not_or, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_not, not_not] at hs
      rw [hs.1, hs.2]

section
variable {k : Type} [Field k] {V : w667230 k}

theorem w331018 {F : Type} [Field F] [Algebra k F] (P : V.v294081 F) {σ : Type} (τ : σ → V.K)
    (hτ : ∀ j, w078076 P.pt (τ j)) (H : MvPolynomial σ ℤ) : w078076 P.pt (MvPolynomial.aeval τ H) ∧
      P.v080867 (MvPolynomial.aeval τ H) = MvPolynomial.aeval (P.v080867 ∘ τ) H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have h : MvPolynomial.aeval τ (MvPolynomial.C a) = algebraMap k V.K (a : k) := by
      rw [MvPolynomial.aeval_C, eq_intCast, map_intCast]
    refine ⟨h ▸ w956822 _ _, ?_⟩
    rw [h, P.v728586]
    simp
  | add p r hp hr =>
    rw [map_add, map_add, P.w127389 hp.1 hr.1, hp.2, hr.2]
    exact ⟨(w461946 P.pt).add_mem hp.1 hr.1, rfl⟩
  | mul_X p j hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, P.w289981 hp.1 (hτ j), hp.2]
    exact ⟨(w461946 P.pt).mul_mem hp.1 (hτ j), rfl⟩

theorem w439833 (f : V.K) : IsOpen {x : V.X | w784698 x f} := isOpen_iff_forall_mem_open.2 fun x hx => by
  obtain ⟨U, hU, h⟩ := w911687 hx.2.1
  obtain ⟨U', hU', h'⟩ := w911687 hx.2.2
  exact ⟨U ∩ U', fun y hy => ⟨hx.1, h y hy.1, h' y hy.2⟩, U.isOpen.inter U'.isOpen, hU, hU'⟩

theorem v662726 (D : V.v211053) : IsClosed D.v843634 :=
  ⟨isOpen_iff_forall_mem_open.2 fun x hx => by
    obtain ⟨U, hU, h⟩ := D.locally x
    refine ⟨U ∩ {y | w784698 y (D.eqn x)}, fun y hy no => no ?_, U.isOpen.inter (w439833 _), hU, not_not.1 hx⟩
    have unit := (h y hy.1).v308409.mul hy.2
    rwa [inv_div, div_mul_cancel₀ _ (D.w707000 x)] at unit⟩

theorem w842997 {f : V.K} (h : f ≠ 0) : w784698 (genericPoint V.X) f :=
  ⟨h, w760595 _, w760595 _⟩

variable [NumberField k] {K D A : V.v211053} {g : ℕ}

theorem w662444 (atlas : w572412) (w641148 : w725322) (dual : w945519) (rank : w893318)
    (form : w179014) (hK : K.w487496) (hA : A.w898903) : ∃ g, Nonempty (v999155 K D A g) := by
  classical
  obtain ⟨m, σ, hσ⟩ := w641148 k V A hA
  obtain ⟨q, s, 𝒜, nonempty, eqn⟩ := atlas k V (Fin 3) ![K, D, A]
  choose f hf using eqn
  obtain ⟨φ, hφ⟩ := w066109.w096859 rank dual form K hK 𝒜.τ 𝒜.independent
  choose sz w240261 using (dual k V 𝒜.τ 𝒜.independent).1
  obtain ⟨b, hb⟩ := (Set.finite_range (sz ∘ Sum.elim (fun x : Fin (q + 1) × Fin s => 𝒜.t x.1 x.2)
    (Sum.elim (fun x : Fin 3 × Fin (q + 1) => f x.1 x.2) σ))).bddAbove
  have small {y : V.K} (le : sz y ≤ q + s + m + sz φ + b) : w854558 (q + s + m + sz φ + b) 𝒜.τ y := by
    obtain ⟨H, ne, size, zero⟩ := w240261 y
    exact ⟨H, ne, w195268 le size, zero⟩
  have all (x) := small ((hb ⟨x, rfl⟩).trans (Nat.le_add_left b _))
  exact ⟨_, ⟨⟨q, s, 𝒜, φ, f 0, f 1, f 2, m, σ, nonempty, ⟨by omega, fun i j => all (.inl (i, j))⟩,
    ⟨hφ, small (by omega)⟩, fun i => ⟨⟨hf 0 i, all (.inr (.inl (0, i)))⟩, ⟨hf 1 i, all (.inr (.inl (1, i)))⟩,
      hf 2 i, all (.inr (.inl (2, i)))⟩, hσ, by omega, fun l => all (.inr (.inr l))⟩⟩⟩

theorem w414965 (S : Finset (w877358 k)) : ∃ R : ℕ+, (∀ v ∈ S, v.norm ((R : ℕ) : k) ≠ 1) ∧
    Real.log (R : ℕ) = Real.log 2 + ∑ v ∈ S, v.w370835 := by
  let p : w877358 k → ℕ := Sum.elim (fun _ => 1) fun v => Ideal.absNorm v.maximalIdeal.asIdeal
  have pos (v : w877358 k) : 0 < p v := by
    cases v with
    | inl _ => exact one_pos
    | inr v => exact one_pos.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
  have all : 0 < ∏ v ∈ S, p v := Finset.prod_pos fun v _ => pos v
  refine ⟨⟨2 * ∏ v ∈ S, p v, by omega⟩, fun v w573381 => ?_, ?_⟩
  · rw [PNat.mk_coe]
    cases v with
    | inl v =>
      change v _ ^ v.mult ≠ 1
      rw [InfinitePlace.map_natCast]
      exact (one_lt_pow₀ (Nat.one_lt_cast.2 (by omega)) InfinitePlace.mult_ne_zero).ne'
    | inr v =>
      obtain ⟨m, hm⟩ := (Finset.dvd_prod_of_mem p w573381).mul_left 2
      refine ne_of_lt ?_
      change v _ < 1
      rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 k) k), FinitePlace.norm_lt_one_iff_mem, hm,
        Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  · rw [PNat.mk_coe, Nat.cast_mul, Real.log_mul (by norm_num) (Nat.cast_ne_zero.2 all.ne'), Nat.cast_prod,
      Real.log_prod fun v _ => Nat.cast_ne_zero.2 (pos v).ne', Nat.cast_ofNat]
    refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
    cases v with
    | inl _ => simp [p, w877358.w370835]
    | inr _ => rfl

namespace v999155
variable (Δ : v999155 K D A g)

theorem v468056 (e : ℕ) : IsClosed (Δ.w504989 e) := by
  refine (((v662726 K).union (v662726 D)).union (v662726 A)).union
    ((IsClosed.union ?_ (w439833 _).isClosed_compl).union ?_)
  · rw [Set.setOf_exists]
    exact isClosed_iUnion_of_finite fun i => (Δ.atlas.U i).1.isOpen.isClosed_compl
  · convert ((w611889 (Fin V.dim) e).subset (t := {H | H ≠ 0 ∧ v992012 e H}) fun _ h => h.2).isClosed_biUnion
      fun H _ => (w439833 (MvPolynomial.aeval Δ.atlas.τ H)).isClosed_compl using 1
    ext x
    simp [and_assoc]

theorem v053975 (e : ℕ) : Δ.w504989 e ≠ Set.univ := fun all => by
  have mem : genericPoint V.X ∈ Δ.w504989 e := all ▸ Set.mem_univ _
  rcases mem with ((h | h) | h) | (⟨i, h⟩ | h) | ⟨H, ne, -, h⟩
  · exact h (w842997 (K.w707000 _))
  · exact h (w842997 (D.w707000 _))
  · exact h (w842997 (A.w707000 _))
  · exact h (w972705 (Δ.nonempty i).choose_spec)
  · exact h (w842997 Δ.sections.1.2.1)
  · refine h (w842997 fun zero => ne ?_)
    have zero' : MvPolynomial.aeval Δ.atlas.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
      rw [MvPolynomial.aeval_map_algebraMap, zero]
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
      ((algebraicIndependent_iff.1 Δ.atlas.independent _ zero').trans (map_zero _).symm)

theorem mono {e e' : ℕ} (le : e ≤ e') : Δ.w504989 e ⊆ Δ.w504989 e' :=
  Set.union_subset_union_right _ (Set.union_subset_union_right _ fun _ ⟨H, ne, size, h⟩ =>
    ⟨H, ne, w195268 le size, h⟩)

theorem w436141 {F : Type} [Field F] [Algebra k F] {P : V.v294081 F} {e : ℕ} (off : P.pt ∉ Δ.w504989 e) :
    (∀ i, P.pt ∈ (Δ.atlas.U i).1) ∧ P.pt ∉ K.v843634 ∧ P.pt ∉ D.v843634 ∧ P.pt ∉ A.v843634 ∧
      w784698 P.pt (Δ.σ 0) ∧ ∀ e' ≤ e, ¬ w536890 e' (P.v080867 ∘ Δ.atlas.τ) := by
  have all (i) : P.pt ∈ (Δ.atlas.U i).1 := by_contra fun h => off (.inr (.inl (.inl ⟨i, h⟩)))
  refine ⟨all, fun h => off (.inl (.inl (.inl h))), fun h => off (.inl (.inl (.inr h))), fun h => off (.inl (.inr h)),
    by_contra fun h => off (.inr (.inl (.inr h))), fun e' le ⟨H, ne, size, zero⟩ =>
      off (.inr (.inr ⟨H, ne, w195268 le size, fun unit => P.w603097.2 unit ?_⟩))⟩
  exact (w331018 P Δ.atlas.τ (fun l => (Δ.atlas.w817967 0 _).2
    (Algebra.subset_adjoin (R := k) (Set.mem_range_self (Δ.atlas.base l))) P.pt (all 0)) H).2.trans zero

theorem w114238 {G : ℕ → ℕ} (w814347 : w096485 G) (ε : ℝ) {w988597 w627752 w053395 : V.w793149}
    (hK : K.w722998 w988597) (hD : D.w722998 w627752) (hA : A.w722998 w053395) :
    ∃ N, Δ.w556194 (G g) ε w988597 w627752 w053395 N := by
  obtain ⟨w555082, w217705⟩ := w454580 k V _ _ Δ.atlas K Δ.κ w988597 (v038148 (G g)) hK fun i => (Δ.equations i).1.1
  obtain ⟨w278384, w401937⟩ := w454580 k V _ _ Δ.atlas D Δ.h w627752 (v038148 (G g)) hD fun i => (Δ.equations i).2.1.1
  obtain ⟨w697783, w636913⟩ := w454580 k V _ _ Δ.atlas A Δ.a w053395 (v038148 (G g)) hA fun i => (Δ.equations i).2.2.1
  obtain ⟨M, hM⟩ := w066109.w197799 w538559 (w713072 w538559) Δ.atlas A
    Δ.a (fun i => (Δ.equations i).2.2.1) Δ.m (Δ.σ 0) (Δ.sections.1.2.2.1 0) (v038148 (G g))
  refine ⟨w555082 * (w278384 * (w697783 * (w697783 * (M * M)))), w217705 _, mul_left_comm w278384 w555082 _ ▸ w401937 _, ?_, fun _ F _ _ _ P off => ?_⟩
  · rw [mul_left_comm w278384, mul_left_comm w555082]
    exact w636913 _
  obtain ⟨all, -, -, w325910, unit, w630204⟩ := Δ.w436141 off
  have small := (w814347 g k V _ _ Δ.atlas Δ.size F P all).resolve_left (w630204 _ le_rfl)
  choose c hc using w066109.w369102 Δ.atlas P ⟨0, all 0⟩
  obtain ⟨finite, low⟩ := hM F P c (fun w => all _) w325910 unit fun w => small w _ (hc w)
  have w305471 := (abs_le.1 (w066109.w522014 w538559 w697783 (w053395 F P) _ finite fun w => by
    rw [sub_neg_eq_add]
    simpa only [mul_one] using w636913 1 F P w (c w) (all _) w325910 (small w _ (hc w))).2).1
  have nonneg (N : ℕ+) : 0 ≤ Real.log (N : ℕ) := Real.log_natCast_nonneg _
  have mul (N N' : ℕ+) : Real.log ((N * N' : ℕ+) : ℕ) = Real.log (N : ℕ) + Real.log (N' : ℕ) := by
    rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 N.ne_zero) (Nat.cast_ne_zero.2 N'.ne_zero)]
  have pos : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have one : (1 : ℝ) ≤ Δ.m := Nat.one_le_cast.2 Δ.sections.1.1
  generalize ∑ᶠ w : w877358 F, -Real.log (w.norm (P.v080867 (Δ.a (c w)))) = x at low w305471
  have w926000 : -(2 * finrank ℚ F * Real.log (M : ℕ)) ≤ x := by
    rcases le_total 0 x with h | h
    · exact (neg_nonpos.2 (mul_nonneg (by positivity) (nonneg M))).trans h
    · exact low.trans (mul_le_of_one_le_left h one)
  unfold w793149.v319926
  rw [div_div, ← Nat.cast_mul, mul_comm (finrank k F), finrank_mul_finrank, le_div_iff₀ pos, mul, mul, mul, mul, mul]
  nlinarith [mul_nonneg (nonneg w555082) pos.le, mul_nonneg (nonneg w278384) pos.le]

theorem w930757 {G : ℕ → ℕ} {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (bound : w534514 G e err)
    (hD : D.w417471) {ε : ℝ} (pos : 0 < ε) {w988597 w627752 w053395 : V.w793149} {N : ℕ+}
    (hN : Δ.w556194 (G g) ε w988597 w627752 w053395 N) (S : Finset (w877358 k)) {F : Type} [Field F] [NumberField F] [Algebra k F]
    {P : V.v294081 F} {B : ℕ} (off : P.pt ∉ Δ.w504989 (max (G g) B)) {X Y : ℝ} (last : X + w225197 S ε N ≤ Y)
    (le : ∀ j ≤ ⌊ε⁻¹⌋₊, e g j (finrank ℚ F) ≤ B ∧
      err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|) ≤ finrank ℚ F * X) : w714041 w988597 w627752 w053395 S ε P Y := by
  obtain ⟨all, w461796, w759489, w325910, -, w630204⟩ := Δ.w436141 off
  obtain ⟨R, unit, hR⟩ := w414965 S
  have nonneg : 0 ≤ Real.log (N : ℕ) := Real.log_natCast_nonneg _
  obtain ⟨j, hj, w159855⟩ : ∃ j ≤ ⌊ε⁻¹⌋₊, 1 / ((j : ℝ) + 1) * (w053395.v319926 P / finrank ℚ k) ≤
      ε * (w053395.v319926 P / finrank ℚ k) + ε * Real.log (N : ℕ) := by
    have low := fun h => hN.2.2.2 h F P fun mem => off (Δ.mono (le_max_left _ _) mem)
    generalize w053395.v319926 P / finrank ℚ k = x at low ⊢
    rcases le_total 0 x with h | h
    · refine ⟨_, le_rfl, (mul_le_mul_of_nonneg_right ?_ h).trans (le_add_of_nonneg_right (by positivity))⟩
      rw [one_div]
      exact inv_le_of_inv_le₀ pos (Nat.lt_floor_add_one _).le
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [Nat.cast_zero, zero_add, div_one, one_mul]
      rcases le_or_gt ε 1 with h₁ | h₁
      · nlinarith [mul_nonneg pos.le nonneg]
      · nlinarith [low h₁]
  have main := ((bound g j k V _ _ Δ.atlas K D A Δ.φ Δ.κ Δ.h Δ.a Δ.m Δ.σ Δ.size Δ.form.1 Δ.form.2
    (fun i => (Δ.equations i).1) hD (fun i => (Δ.equations i).2.1) Δ.sections.1 Δ.sections.2.1 Δ.sections.2.2
    (fun i => (Δ.equations i).2.2) F P all w461796 w759489 w325910).resolve_left
      (w630204 _ (le_max_left _ _))).resolve_left (w630204 _ ((le j hj).1.trans (le_max_right _ _)))
    w988597 w627752 w053395 S N R hN.1 hN.2.1 hN.2.2.1 unit
  have n : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 finrank_pos
  have f : (0 : ℝ) < finrank k F := Nat.cast_pos.2 finrank_pos
  have small : err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F / finrank ℚ k ≤ X := by
    rw [div_div, ← Nat.cast_mul, mul_comm (finrank k F), finrank_mul_finrank,
      div_le_iff₀' (Nat.cast_pos.2 finrank_pos)]
    exact (le j hj).2
  have main' := div_le_div_of_nonneg_right main n.le
  rw [add_div, add_div, add_div, add_div, mul_div_assoc, mul_div_cancel_left₀ _ n.ne', hR] at main'
  unfold w225197 at last
  unfold w714041
  linarith
end v999155

theorem w112389 (S : Finset (w877358 k)) {ε : ℝ} (pos : 0 < ε) (N : ℕ+) : 0 ≤ w225197 S ε N :=
  add_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (mul_nonneg two_pos.le
    (add_nonneg (Real.log_nonneg one_le_two) (Finset.sum_nonneg fun v _ => ((w538559 k).2.1 v 1 1).2.2.1)))
end

theorem w063107 {d x c : ℝ} (B : ℕ) (one : 1 ≤ d) (hx : 0 ≤ x) (hc : 0 ≤ c) :
    B * ((1 + Real.log d) ^ B + x) + c ≤ 2 ^ B * (B + c) * Real.log (2 * d) ^ B * (1 + x) := by
  have nonneg := Real.log_nonneg one
  have base : 1 + Real.log d ≤ 2 * Real.log (2 * d) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith [Real.log_two_gt_d9]
  have le : (1 + Real.log d) ^ B ≤ (2 * Real.log (2 * d)) ^ B := pow_le_pow_left₀ (by positivity) base B
  have w641148 : 1 ≤ (2 * Real.log (2 * d)) ^ B := (one_le_pow₀ (by linarith)).trans le
  rw [mul_right_comm (2 ^ B), ← mul_pow]
  generalize (2 * Real.log (2 * d)) ^ B = y at le w641148
  generalize (1 + Real.log d) ^ B = u at le
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  nlinarith [mul_le_mul_of_nonneg_left le hB, mul_nonneg (sub_nonneg.2 w641148) hc,
    mul_nonneg (sub_nonneg.2 w641148) (mul_nonneg hB hx), mul_nonneg (zero_le_one.trans w641148) (mul_nonneg hc hx)]

theorem w844133 (atlas : w572412) (w641148 : w725322) (dual : w945519) (rank : w893318)
    (form : w179014) {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
    (mono : ∀ b b' j j', b ≤ b' → j ≤ j' → T b j ≤ T b' j') (w814347 : w096485 G)
    (w771921 : w534514 G (fun g j d => T (g + d) j) fun g j d L => L + T (g + d) j)
    (all : w534514 G (fun g j _ => T g j) fun g j d L => T g j * (d * (1 + Real.log d) ^ T g j + L)) :
    w404103 G T := by
  intro k _ _ V K D A hK hD hA
  refine ⟨w662444 atlas w641148 dual rank form hK hA, fun g Δ => ⟨fun e => ⟨Δ.v468056 e, Δ.v053975 e⟩,
    fun ε pos w988597 w627752 w053395 => ⟨Δ.w114238 w814347 ε, fun N hN S F _ _ _ P B off => ?_⟩⟩⟩
  have one : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have L : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have root : finrank ℚ F * w766765 F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ (by positivity)
  refine ⟨fun r hr hB => Δ.w930757 w771921 hD pos hN S off (add_assoc _ _ _).le fun j hj => ?_, fun hB =>
    Δ.w930757 all hD pos hN S off (w063107 B one (div_nonneg L (by positivity)) (w112389 S pos N))
      fun j hj => ?_⟩
  · have le : T (g + finrank ℚ F) j ≤ B := hB ▸ mono _ _ _ _ (Nat.add_le_add_left (by
      rw [← finrank_mul_finrank ℚ k F, mul_comm]
      exact Nat.mul_le_mul_right _ hr) g) hj
    refine ⟨le, ?_⟩
    rw [mul_add, root]
    exact add_le_add le_rfl ((Nat.cast_le.2 le).trans (le_mul_of_one_le_left (Nat.cast_nonneg B) one))
  · have le : T g j ≤ B := hB ▸ mono _ _ _ _ le_rfl hj
    refine ⟨le, ?_⟩
    have base : 1 ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_nonneg one)
    rw [mul_left_comm, mul_add (finrank ℚ F : ℝ), root]
    exact mul_le_mul (Nat.cast_le.2 le) (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ base le)
      (by positivity)) le_rfl) (by positivity) (Nat.cast_nonneg B)

theorem w501210 {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (h : w404103 G T) : w970003 := by
  intro k _ _ V K D A hK hD hA ε pos
  obtain ⟨⟨g, ⟨Δ⟩⟩, h⟩ := h k V K D A hK hD hA
  obtain ⟨closed, h⟩ := h g Δ
  have ne (e) : (⟨_, (closed e).1⟩ : Closeds V.X) ≠ ⊤ := fun top => (closed e).2 (congrArg Closeds.carrier top)
  refine ⟨fun r => ⟨_, ne (max (G g) (T (g + r * finrank ℚ k) ⌊ε⁻¹⌋₊)), Set.subset_union_left,
    fun S w988597 w627752 w053395 wK w125640 w362677 => ?_⟩, _, T g ⌊ε⁻¹⌋₊, ne (max (G g) (T g ⌊ε⁻¹⌋₊)), Set.subset_union_left,
    fun S w988597 w627752 w053395 wK w125640 w362677 => ?_⟩
  all_goals obtain ⟨N, hN⟩ := (h ε pos w988597 w627752 w053395).1 wK w125640 w362677
  · exact ⟨_, fun F _ _ _ hr P off => ((h ε pos w988597 w627752 w053395).2 N hN S F P _ off).1 r hr rfl⟩
  · exact ⟨_, fun F _ _ _ P off => ((h ε pos w988597 w627752 w053395).2 N hN S F P _ off).2 rfl⟩

open w439130.V.w121505

theorem w822680 (b b' j j' : ℕ) (hb : b ≤ b') (hj : j ≤ j') : w544595 b j ≤ w544595 b' j' := by
  have w719260 (h : ℕ) {x y : ℕ} (le : x ≤ y) : w351061.w719260 h x ≤ w351061.w719260 h y := by
    induction h with
    | zero => exact le
    | succ h ih => exact Nat.pow_le_pow_right two_pos ih
  exact w719260 3 ((Nat.pow_le_pow_left (Nat.add_le_add_right hj 2) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
    (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hb 1) 5)))))

open w439130.V.w052580 in
theorem w681323 : w404103 w350872 w544595 :=
  have atlas := w918162 w934060 w157202 w021581
    (w496060 w021581)
  w844133 atlas (w346958 (w855691 w673138 w831452) atlas
    w401161.dual w868899) w401161.dual w618598 w052696 w822680
    w289463.2 w571057 w620065

theorem w334699 : w970003 := w501210 w681323

end w439130.w197636

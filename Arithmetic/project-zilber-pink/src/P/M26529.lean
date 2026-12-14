import P.M36531
import P.M20670

set_option autoImplicit false
noncomputable section
namespace w056784.w675311
open Matrix Complex MvPolynomial Filter Topology
open w810138 w228282 w810138.w645496.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
attribute [local irreducible] w299695.E w299695.w731930

def lam {a b c : ℕ} (A : Fin a → v460876 g ℤ) (B : Fin b → w772616 g r ℤ) (C : Fin c → w599178 r ℤ) (y : w772616 g r ℝ) :
    (Fin a ⊕ Fin b ⊕ Fin c → ℝ) →ₗ[ℝ] W g r where
  toFun x := (∑ i, x (.inl i) • (A i).map Int.cast, ∑ i, x (.inr (.inl i)) • (B i).map Int.cast,
    ∑ i, x (.inr (.inr i)) • (C i).map Int.cast + (2 : ℝ)⁻¹ • w601501 y (∑ i, x (.inr (.inl i)) • (B i).map Int.cast))
  map_add' x x' := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Prod.mk_add_mk, w601501, transpose_add, Matrix.add_mul,
      Matrix.mul_add]
    congr 2
    module
  map_smul' s x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Prod.smul_mk, w601501, transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, RingHom.id_apply]
    congr 2
    module

section
variable {k₀ k₁ k₂ : ℕ} {a : Fin k₀ → v460876 g ℤ} {β : Fin k₁ → w772616 g r ℤ} {μ : Fin k₂ → w599178 r ℤ} {y : w772616 g r ℝ} {c : w599178 r ℝ}

theorem w777790 {N q : ℕ} (w223984 : w789840 ((q : ℝ) • y)) (c1 : w789840 ((q : ℝ) • c)) {x} {n : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → ℤ}
    (hn : (N : ℝ) • x = fun i => (n i : ℝ)) : w789840 ((N : ℝ) • (lam a β μ y x).1) ∧
      w789840 (((2 * N * q : ℕ) : ℝ) • (y + (lam a β μ y x).2.1)) ∧ w789840 (((2 * N * q : ℕ) : ℝ) • (c + (lam a β μ y x).2.2)) := by
  have z := map_smul (lam a β μ y) (N : ℝ) x
  rw [hn] at z
  generalize lam a β μ y x = w at z
  have z0 := w789840.v078602 (fun i => n (.inl i)) a
  have w617143 := w789840.v078602 (fun i => n (.inr (.inl i))) β
  have w020316 := w789840.v078602 (fun i => n (.inr (.inr i))) μ
  have e0 : ∑ i, (n (.inl i) : ℝ) • (a i).map Int.cast = (N : ℝ) • w.1 := congrArg (·.1) z
  have e1 : ∑ i, (n (.inr (.inl i)) : ℝ) • (β i).map Int.cast = (N : ℝ) • w.2.1 := congrArg (·.2.1) z
  have e2 : ∑ i, (n (.inr (.inr i)) : ℝ) • (μ i).map Int.cast + (2 : ℝ)⁻¹ • w601501 y
    (∑ i, (n (.inr (.inl i)) : ℝ) • (β i).map Int.cast) = (N : ℝ) • w.2.2 := congrArg (·.2.2) z
  rw [e1] at w617143 e2
  rw [eq_sub_of_add_eq e2] at w020316
  clear z e1 e2 hn
  refine ⟨e0 ▸ z0, ?_, ?_⟩
  · convert (w223984.smul (2 * N)).add (w617143.smul (2 * q)) using 1
    push_cast
    module
  · convert ((c1.smul (2 * N)).add (w020316.smul (2 * q))).add (w223984.w601501 w617143) using 1
    simp only [w601501, transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
    push_cast
    module

theorem w932159 (h1 : v804937) {N Y : ℕ} {X : ℝ} (w314287 : (N : ℝ) ≠ 0) {u : v460876 g ℝ} (z : w789840 ((N : ℝ) • u)) (x1 : w915899 1 u)
    (w838305 : ∀ i j, |u i j| ≤ X) (w624511 : (Fintype.card (w613553 g) * (Fintype.card (w613553 g) * (N * X * (N * X))) : ℝ) ≤ Y) {τ : w300491 g}
    (h : w527443 u τ) : ∃ t : v460876 g ℤ, w238469 t ∧ w645496.w290982 ⊤ t τ ∧ |(t * t).trace| ≤ Y := by
  obtain ⟨t, ht⟩ := z
  change w163463 t = _ at ht
  refine ⟨t, w027684.1 ?_, ⟨trivial, fun B _ e => w799224 h1 x1 h (smul_right_injective _ w314287 ?_)⟩, ?_⟩
  · rw [ht, w238469, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, show _ + _ = _ from x1.v657442, smul_zero]
  · beta_reduce
    rw [← mul_smul_comm, ← smul_mul_assoc, ← ht, ← w351777, ← w229953, e, w229953]
  · have b : ∀ i j, |w163463 t i j| ≤ N * X := fun i j => by
      rw [ht, Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (w838305 i j) N.cast_nonneg
    have : |(w163463 t * w163463 t).trace| ≤ Y := ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => w954770 b b i i).trans_eq (nsmul_eq_mul _ _))).trans w624511
    rw [w314964] at this
    exact_mod_cast this

theorem w180156 (w747348 : w971503) (P : MvPolynomial (w247873 g r M) ℂ) (τ : w300491 g) (v : w772616 g r ℝ) (S : w300491 r) (x : Fin k₂ → ℂ)
    (h : ∀ x : Fin k₂ → ℂ, v749107 τ v (∑ i, x i • (μ i).map Int.cast + S) ∈ w982834 g r)
    (h0 : ∀ x : Fin k₂ → ℝ, eval (w228282.co M (v749107 τ v (∑ i, (x i : ℂ) • (μ i).map Int.cast + S))) P = 0) :
    eval (w228282.co M (v749107 τ v (∑ i, x i • (μ i).map Int.cast + S))) P = 0 := by
  have w464246 : AnalyticOnNhd ℂ (fun z : ℂ => eval (w228282.co M (v749107 τ v (∑ i, ((x i).re + (x i).im * z) • (μ i).map Int.cast + S))) P)
      Set.univ := fun z _ => w341602 w747348 P (fun i j => by
    clear h h0
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;>
      simp only [v749107, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply] <;> fun_prop) (h _)
  have := w464246.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ ((0 : ℝ) : ℂ)) ((continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (s := {0}ᶜ)
      fun x (h : x ≠ 0) => ofReal_injective.ne h).frequently (Frequently.of_forall fun z => by
        simpa only [ofReal_add, ofReal_mul] using h0 fun i => (x i).re + (x i).im * z)) (Set.mem_univ I)
  simp only [re_add_im] at this
  exact this

theorem w863695 (f : w645496.Frame) (w747348 : w971503) (w166225 : w907858) {𝔩 : Lie (g + r)} {𝔥 : Lie g} {B : Submodule ℚ (w772616 g r ℚ)} {L : w228282.Sub r}
    {N q Y R : ℕ} {X : ℝ} (w314287 : (N : ℝ) ≠ 0) (w223984 : w789840 ((q : ℝ) • y)) (c1 : w789840 ((q : ℝ) • c))
    (d1 : ∀ T, w228282.w668408 𝔩 T → ∃ τ v s, s.IsSymm ∧ (w810138.w668408 𝔥 τ ∧ v ∈ w821985 ℝ B ∧ s ∈ w821985 ℂ L) ∧
      T = v749107 τ (v + y) (s + v708981 (c + (2 : ℝ)⁻¹ • w601501 y v)))
    (d2 : ∀ τ v s, s.IsSymm → w810138.w668408 𝔥 τ ∧ v ∈ w821985 ℝ B ∧ s ∈ w821985 ℂ L →
      w228282.w668408 𝔩 (v749107 τ (v + y) (s + v708981 (c + (2 : ℝ)⁻¹ • w601501 y v))))
    (a2 : ∀ Y, Y ∈ w398963 𝔥 ↔ ∃ x : Fin k₀ → ℝ, ∑ l, x l • (a l).map Int.cast = Y)
    (e2 : ∀ Y, Y ∈ w821985 ℝ B ↔ ∃ x : Fin k₁ → ℝ, ∑ l, x l • (β l).map Int.cast = Y)
    (w066881 : ∀ Y, Y ∈ w821985 ℂ L ↔ ∃ x : Fin k₂ → ℂ, ∑ l, x l • (μ l).map Int.cast = Y)
    (w398963 : ∀ x : Fin k₂ → ℝ, v708981 (∑ i, x i • (μ i).map Int.cast) = ∑ i, (x i : ℂ) • (μ i).map Int.cast)
    (w081994 : ∀ S ∈ w821985 ℂ L, S.IsSymm)
    (rel : ∀ x τ, w810138.w668408 𝔥 τ → w527443 (lam a β μ y x).1 τ → ∃ T, T = v749107 τ ((lam a β μ y x).2.1 + y)
      (v708981 (c + (lam a β μ y x).2.2)) ∧ w228282.w668408 𝔩 T ∧ v667774 ((0, y, c) + lam a β μ y x) T) {τ₁} (t1 : w810138.w668408 𝔥 τ₁)
    {x₀ : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → ℤ} {w₀ : W g r}
    (hw : ∀ x, w₀ + lam a β μ y x = (0, y, c) + lam a β μ y (fun i => x₀ i + x i))
    (box : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → w915899 1 (w₀ + lam a β μ y x).1 ∧ (∀ i j, |(w₀ + lam a β μ y x).1 i j| ≤ X) ∧
      (∀ i j, |(w₀ + lam a β μ y x).2.1 i j| ≤ X) ∧ ∀ i j, |(w₀ + lam a β μ y x).2.2 i j| ≤ X)
    (w007793 : ∀ e ≤ R, ∀ P : MvPolynomial (w247873 g r M) ℂ, P.IsHomogeneous e → (∀ k : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (N + 1),
      (w₀ + lam a β μ y fun i => (k i : ℕ) / N) ∈ w430761 M P) → ∀ x ε, w915899 ε (w₀ + lam a β μ y x).1 → w₀ + lam a β μ y x ∈ w430761 M P)
    (w624511 : (Fintype.card (w613553 g) * (Fintype.card (w613553 g) * (N * X * (N * X))) : ℝ) ≤ Y) :
    ∃ p : Fin (Fintype.card (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (N + 1))) → w300491 (g + r),
      (∀ j, w228282.w668408 𝔩 (p j) ∧ w234236 (2 * N * q) Y (p j)) ∧ ∀ e ≤ R, ∀ P : MvPolynomial (w247873 g r M) ℂ, P.IsHomogeneous e →
        (∀ j, eval (w228282.co M (p j)) P = 0) → ∀ T, w228282.w668408 𝔩 T → eval (w228282.co M T) P = 0 := by
  have w715738 : ∀ k : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (N + 1), ∃ T, (w228282.w668408 𝔩 T ∧ w234236 (2 * N * q) Y T) ∧
      v667774 (w₀ + lam a β μ y fun i => (k i : ℕ) / N) T := fun k => by
    obtain ⟨x1, w838305, -⟩ := box (fun i => (k i : ℕ) / N) fun i => ⟨by positivity, div_le_one_of_le₀
      (Nat.cast_le.2 (Nat.le_of_lt_succ (k i).2)) (Nat.cast_nonneg _)⟩
    rw [hw] at x1 w838305 ⊢
    rw [Prod.fst_add, zero_add] at x1 w838305
    obtain ⟨z0, w617143, w020316⟩ := w777790 (a := a) (β := β) (μ := μ) (N := N) (x := fun i => (x₀ i : ℝ) + (k i : ℕ) / N)
      (n := fun i => N * x₀ i + (k i : ℕ)) w223984 c1 (funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, mul_add, mul_div_cancel₀ _ w314287]; push_cast; rfl)
    obtain ⟨τ, w247127, w187560⟩ := w986908 f.w831488 f.w327293 f.w362824 f.w566668 f.w688367 f.w847376 ((f.w624923 g τ₁).2.1 _ t1).1 x1 ((a2 _).2 ⟨_, rfl⟩)
    obtain ⟨T, -, r1, r2⟩ := rel _ τ ⟨w247127.1, t1.2.1, sub_add_cancel (w040329 τ) (w040329 τ₁) ▸ add_mem w247127.2 t1.2.2⟩ w187560
    have w080042 := r2.2.1
    rw [Prod.fst_add, zero_add] at w080042
    exact ⟨T, ⟨r1, r2.1, w932159 f.w831488 w314287 z0 x1 w838305 w624511 w080042, by rw [r2.2.2.1]; exact w617143, _, r2.2.2.2, w020316⟩, r2⟩
  choose p p1 p2 using w715738
  refine ⟨fun j => p ((Fintype.equivFin _).symm j), fun j => p1 _, fun e he P hP h0 T hT => ?_⟩
  obtain ⟨τ, v, s, -, ⟨h1, h2, h3⟩, rfl⟩ := d1 T hT
  obtain ⟨x1, e1⟩ := (a2 _).1 h1.2.2
  obtain ⟨w838305, rfl⟩ := (e2 _).1 h2
  obtain ⟨w862646, rfl⟩ := (w066881 _).1 h3
  have w735969 := w509256 f.w831488 h1.1 (fun i j => w604729 τ ▸ (w449225 (w701199 ((f.w831488 g).1 τ h1.1).2.2.1.posSemidef) i j).1)
    (lt_max_of_lt_left one_pos) (le_max_right _ _)
  refine w180156 w747348 P _ _ _ _ (fun x => (d2 τ _ _ (w081994 _ ((w066881 _).2 ⟨_, rfl⟩)) ⟨h1, h2, (w066881 _).2 ⟨_, rfl⟩⟩).1) fun w023185 => ?_
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim x1 (Sum.elim w838305 w023185) := ⟨_, rfl⟩
  have w694113 : (lam a β μ y x).1 = w040329 τ := hx ▸ e1
  obtain ⟨T, w033666, -, r2⟩ := rel x τ h1 (by rw [w694113]; exact ⟨h1.1, rfl⟩)
  obtain ⟨ε, w915672⟩ : ∃ ε, w915899 ε ((0, y, c) + lam a β μ y x).1 := ⟨_, by rw [Prod.fst_add, zero_add, w694113]; exact w735969⟩
  have w574061 : (w₀ + lam a β μ y fun i => x i - x₀ i) = (0, y, c) + lam a β μ y x := by simp only [hw, add_sub_cancel]
  have w126696 := w007793 _ he P hP (fun k => ⟨p k, p2 k, by simpa using h0 (Fintype.equivFin _ k)⟩) (fun i => x i - x₀ i) ε
  rw [w574061] at w126696
  obtain ⟨T', w080042, w773159⟩ := w126696 w915672
  have w727708 := (v667774.eq f.w831488 w166225 w915672 r2 w080042).trans w033666
  subst w727708 hx
  refine Eq.trans (congrArg (fun S => eval (w228282.co M (v749107 τ _ S)) P) ?_) w773159
  rw [← w398963, v708981, v708981, ← Matrix.map_add _ ofReal_add, add_left_comm]
  rfl
end

theorem w455129 {a b c : ℕ} (A : Fin a → v460876 g ℤ) (B : Fin b → w772616 g r ℤ) (C : Fin c → w599178 r ℤ) (y : w772616 g r ℝ) (x) :
    (lam A B C y x).1 = ∑ i, x (.inl i) • (A i).map Int.cast := rfl

theorem w934099 {t : v460876 g ℝ} {ε δ : ℝ} (h : w915899 ε t) (h0 : 0 < δ) (e : δ ≤ ε) : w915899 δ t := by
  simpa using w915899.add (δ := ε - δ) (a := 0) (u := 0) (by simpa using h) h0 (by simp [w238469]) (by simp) (by simpa using e)

variable (f : w645496.Frame) (w747348 : w971503) (w209527 : w299695.w346314) (G : w486896) (l : w326116) (cn : w804152)
include f w747348 w209527 G l cn

theorem w671179 {R : ℕ} (lv : v080436 6 g M) (w785716 : w863139 g r M R) (A : w299695.w767388 g M R) {𝒯}
    (b : w521616 g r M 𝒯) {P : MvPolynomial (w247873 g r M) ℂ} {e : ℕ} (hP : P.IsHomogeneous e) (he : e ≤ R)
    {ι : Type} [Fintype ι] (w : W g r) (Λ : (ι → ℝ) →ₗ[ℝ] W g r)
    (c : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → w915899 1 (w + Λ x).1 ∧ (∀ i j, |(w + Λ x).1 i j| ≤ R) ∧
      (∀ i j, |(w + Λ x).2.1 i j| ≤ R) ∧ ∀ i j, |(w + Λ x).2.2 i j| ≤ R) {Q : ℕ} (hQ : w299695.E 14 R ≤ Q)
    (h : ∀ k : ι → Fin (Q * Q + 1), (w + Λ fun i => (k i : ℕ) / (Q * Q : ℕ)) ∈ w430761 M P) {y ε} (hy : w915899 ε (w + Λ y).1) :
    w + Λ y ∈ w430761 M P := by
  classical
  have k := w778835 (Z := {x | w + Λ x ∈ w430761 M P}) (Γ := Set.range fun k : Fin (Q * Q + 1) => ((k : ℕ) / (Q * Q : ℕ) : ℝ))
    (I := Set.Icc 0 1) (a := 0) (Set.range_subset_iff.2 fun k => ⟨by positivity, div_le_one_of_le₀
      (Nat.cast_le.2 (Nat.le_of_lt_succ k.2)) (Nat.cast_nonneg _)⟩) ⟨le_rfl, zero_le_one⟩ (fun x i x1 w838305 H => by
      have e : ∀ s, w + Λ (Function.update x i s) = w + Λ x + s • Λ (Pi.single i 1) := fun s => by
        rw [add_assoc, ← map_smul, ← map_add]
        congr 2
        funext j
        rcases eq_or_ne j i with rfl | e <;> simp [*]
      simp only [Set.mem_ofPred_eq, e] at H ⊢
      exact w252617 f w747348 w209527 G l cn lv w785716 A b hP he (fun s hs => e s ▸ c _ fun j => by
        rcases eq_or_ne j i with rfl | e <;> simp only [Function.update_self, Function.update_of_ne, ne_eq,
          not_false_eq_true, *]) hQ fun k hk => H _ ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩) fun x hx => by
      choose k hk using hx
      exact funext hk ▸ h k
  let m : ι → ℝ := fun _ => 1 / 2
  have p := lt_min one_pos hy.1
  have ev : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, m i + s * (y - m) i ∈ Set.Icc (0 : ℝ) 1 := eventually_all.2 fun i =>
    ((by fun_prop : Continuous fun s : ℝ => m i + s * (y - m) i).tendsto' 0 (1 / 2) (by simp [m]))
      (Icc_mem_nhds (a := (0 : ℝ)) (b := 1) (by norm_num) (by norm_num))
  simpa using w459133 f l.w176739 w747348 w209527 (P := P) (w := w + Λ m) (u := Λ (y - m)) (ε := min 1 ε) (fun s hs => by
    convert (w934099 (c m fun _ => by norm_num [m]).1 p (min_le_left _ _)).conv (w934099 hy p (min_le_right _ _))
      (sub_nonneg.2 hs.2) hs.1 (by simp) using 1
    · ring
    · simp only [map_sub, Prod.fst_add, Prod.smul_fst, Prod.fst_sub]
      module) ⟨le_rfl, zero_le_one⟩ (ev.mono fun s hs => by
      rw [add_assoc, ← map_smul, ← map_add]; exact k _ hs) 1 ⟨zero_le_one, le_rfl⟩

set_option maxHeartbeats 1600000 in
theorem w623496 {R : ℕ} (lv : v080436 6 g M) (w785716 : w863139 g r M R) (A : w299695.w767388 g M R) {𝒯} (w841755 : w521616 g r M 𝒯)
    {𝔩 w431854 : Lie (g + r)} {q : ℕ} {v₀ : w772616 g r ℤ} {s₀ : w599178 r ℤ} (q0 : 0 < q) (w087246 : q ≤ R) (hs : s₀.IsSymm)
    (hv₀ : ∀ i j, |v₀ i j| ≤ R) (hs₀ : ∀ i j, |s₀ i j| ≤ R)
    (w391106 : w773707 (v453658 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) w431854 𝔩) (w : v599993 g r ∈ w431854)
    (n0 : w591806 (v918797 w431854).toSubmodule R) (n1 : w591806 (v527400 w431854) R) (w570428 : w591806 (v638756 w431854) R) {T₁} (h : w228282.w668408 𝔩 T₁)
    (hx : ∀ i j, |w040329 (v918804 T₁) i j| ≤ R) : ∃ n q', n ≤ w299695.E 17 R ∧ 0 < q' ∧ q' ≤ w299695.E 17 R ∧ ∃ p : Fin n → w300491 (g + r),
      (∀ j, w228282.w668408 𝔩 (p j) ∧ w234236 q' (w299695.E 17 R) (p j)) ∧ ∀ e ≤ R, ∀ P : MvPolynomial (w247873 g r M) ℂ, P.IsHomogeneous e →
        (∀ j, eval (w228282.co M (p j)) P = 0) → ∀ T, w228282.w668408 𝔩 T → eval (w228282.co M T) P = 0 := by
  classical
  obtain ⟨hR, hκ⟩ := w299695.w389216 A
  have hr := (Nat.le_add_left r g).trans w785716.2
  have w166225 := l.w176739
  have sc : ((q : ℚ)⁻¹ • s₀.map (Int.cast : ℤ → ℚ)).IsSymm := (hs.map _).smul _
  obtain ⟨w419095, d1, d2⟩ := w229576 f l sc w391106 w h
  have w105579 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 q0
  have w476996 : ∀ {m n : Type} (v : Matrix m n ℤ), (∀ i j, |v i j| ≤ R) → w789840 ((q : ℝ) • w343542 ((q : ℚ)⁻¹ • v.map Int.cast)) ∧
      ∀ i j, |w343542 ((q : ℚ)⁻¹ • v.map Int.cast) i j| ≤ R := fun v w573381 => ⟨⟨v, by ext; simp [w343542, q0.ne']⟩, fun i j => by
    simpa [w343542] using (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ w105579)).trans
      (show |(v i j : ℝ)| ≤ R by exact_mod_cast w573381 i j)⟩
  obtain ⟨w223984, y2⟩ := w476996 v₀ hv₀
  obtain ⟨c1, c2⟩ := w476996 s₀ hs₀
  replace sc : (w343542 _).IsSymm := sc.map _
  generalize w343542 ((q : ℚ)⁻¹ • v₀.map Int.cast) = y, w343542 ((q : ℚ)⁻¹ • s₀.map Int.cast) = c at *
  obtain ⟨k₀, w450000, a, a1, a2⟩ := w083519 n0
  obtain ⟨k₁, w456038, β, e1, e2⟩ := w083519 n1
  obtain ⟨k₂, w475049, μ, m1, w066881⟩ := w083519 w570428
  replace a2 : ∀ Y, Y ∈ w398963 (v918797 w431854) ↔ _ := a2 ℝ
  have w398963 : ∀ x : Fin k₂ → ℝ, v708981 (∑ i, x i • (μ i).map Int.cast) = ∑ i, (x i : ℂ) • (μ i).map Int.cast := fun x => by
    ext; simp [v708981, Matrix.sum_apply]
  have w081994 : ∀ S ∈ w821985 ℂ (v638756 w431854), S.IsSymm := fun S hS => Submodule.span_induction (by
    rintro _ ⟨S, hS, rfl⟩; exact (w419095 S hS).map _) isSymm_zero (fun _ _ _ _ => IsSymm.add) (fun c _ _ h => h.smul c) hS
  have rel : ∀ x τ, w810138.w668408 (v918797 w431854) τ → w527443 (lam a β μ y x).1 τ → ∃ T, T = v749107 τ ((lam a β μ y x).2.1 + y)
      (v708981 (c + (lam a β μ y x).2.2)) ∧ w228282.w668408 𝔩 T ∧ v667774 ((0, y, c) + lam a β μ y x) T := fun x τ h1 h2 => by
    have m := (w066881 ℂ _).2 ⟨_, (w398963 fun i => x (.inr (.inr i))).symm⟩
    have := d2 τ _ _ (w081994 _ m) ⟨h1, (e2 ℝ _).2 ⟨fun i => x (.inr (.inl i)), rfl⟩, m⟩
    rw [v708981, v708981, ← Matrix.map_add _ ofReal_add, add_left_comm] at this
    obtain ⟨-, w583709, w462446, w810668, -⟩ := (w166225 g r).2.1 τ h1.1 ((lam a β μ y x).2.1 + y) (v708981 (c + (lam a β μ y x).2.2))
      (IsSymm.map (sc.add (IsSymm.add (Matrix.map_injective ofReal_injective (w081994 _ m)) (IsSymm.smul
        ((l.w057649 g r).1 ℝ 0 0 0 0 0 y _ 0 0).2.2.2.1 _))) _)
    exact ⟨_, rfl, this, this.1, by rwa [w583709, Prod.fst_add, zero_add], w462446.trans (add_comm _ _), w810668⟩
  obtain ⟨τ₁, t1, hx⟩ : ∃ τ, w810138.w668408 (v918797 w431854) τ ∧ ∀ i j, |w040329 τ i j| ≤ R := by
    obtain ⟨τ, v, s, -, h', e⟩ := d1 _ h
    have e' : ∀ (v : w772616 g r ℝ) s, v918804 (v749107 τ v s) = τ := fun v s => by ext; simp [v918804, v749107]
    exact ⟨τ, h'.1, by rwa [e, e'] at hx⟩
  obtain ⟨ξ, hξ⟩ := (a2 _).1 t1.2.2
  simp only [Fintype.card_sum, Fintype.card_fin] at w450000 w456038 w475049
  have w669257 := le_refl R
  replace w450000 := w450000.trans (w299695.w938564 hR (by repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775))
  replace w456038 := w456038.trans (w299695.w938564 hR (by repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775))
  replace w475049 := w475049.trans (w299695.w938564 hR (by repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775))
  have io := w299695.w079476 hR hκ
  have w588463 := w299695.w633640 1 R
  obtain ⟨K, K', K0, K1, K2⟩ : ∃ K K' : ℝ, 0 < K' ∧ K' = Fintype.card (w613553 g) * R + 1 ∧
      K = (1 + Fintype.card (w613553 g) * (Fintype.card (Fin k₀) * R)) * K' := ⟨_, _, by positivity, rfl, rfl⟩
  let x₀ : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → ℤ := Sum.elim (fun i => ⌊K * ξ i⌋) 0
  have w521249 : ∀ i k, |J (Fin g) ℝ i k| ≤ 1 := by
    rintro (i | i) (k | k) <;> simp [J, one_apply] <;> split_ifs <;> simp
  obtain ⟨w₀, hw⟩ : ∃ w₀ : W g r, ∀ x, w₀ + lam a β μ y x = (0, y, c) + lam a β μ y (fun i => x₀ i + x i) :=
    ⟨(0, y, c) + lam a β μ y fun i => x₀ i, fun x => by rw [add_assoc, ← map_add]; rfl⟩
  have box : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → w915899 1 (w₀ + lam a β μ y x).1 ∧
      (∀ i j, |(w₀ + lam a β μ y x).1 i j| ≤ w299695.E 2 R) ∧ (∀ i j, |(w₀ + lam a β μ y x).2.1 i j| ≤ w299695.E 2 R) ∧
      ∀ i j, |(w₀ + lam a β μ y x).2.2 i j| ≤ w299695.E 2 R := fun x hx' => by
    have x1 : ∀ i, |((x₀ (.inr i) : ℤ) : ℝ) + x (.inr i)| ≤ 1 := fun i => by
      simpa [x₀, abs_of_nonneg (hx' _).1] using (hx' _).2
    have u1 := w035924 (c := fun i => x (.inl i) - Int.fract (K * ξ i)) (B := fun i => (a i).map Int.cast) (fun i =>
      abs_le.2 ⟨by linarith [(hx' (.inl i)).1, Int.fract_lt_one (K * ξ i)],
        by linarith [(hx' (.inl i)).2, Int.fract_nonneg (K * ξ i)]⟩) a1
    have w780697 := w035924 (B := fun i => (β i).map Int.cast) (fun i => x1 (.inl i)) e1
    have w991243 := w035924 (B := fun i => (μ i).map Int.cast) (fun i => x1 (.inr i)) m1
    have e : (w₀ + lam a β μ y x).1 = K • w040329 τ₁ + ∑ i, (x (.inl i) - Int.fract (K * ξ i)) • (a i).map Int.cast := by
      rw [hw, ← hξ, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine (zero_add _).trans ((w455129 a β μ y _).trans (Finset.sum_congr rfl fun i _ => ?_))
      rw [smul_smul, ← add_smul, Int.fract]
      exact congrArg (· • _) (by simp only [x₀, Sum.elim_inl]; ring)
    have w646443 : 0 < K := by rw [K2]; positivity
    have w067778 := w509256 f.w831488 t1.1 hx K0 (K1 ▸ le_add_of_nonneg_right zero_le_one)
    simp only [Fintype.card_fin] at u1 w780697 w991243 K2
    refine ⟨e ▸ w915899.add (by simpa [K2, K0.ne'] using w067778.conv w067778 w646443.le le_rfl (by simpa using w646443)) one_pos
      (w778110 t1.2.1 ((a2 _).2 ⟨_, rfl⟩)) u1 le_rfl, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · rw [e]
      exact ((abs_add_le _ _).trans (add_le_add ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hx i j)
        (abs_nonneg _))) (u1 i j))).trans (w299695.w117147 (k := 1) hR (by rw [K2, K1]; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775))
    · rw [hw]
      exact ((abs_add_le _ _).trans (add_le_add (y2 i j) (w780697 i j))).trans (w299695.w117147 (k := 1) hR (by repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775))
    · rw [hw]
      exact ((abs_add_le _ _).trans (add_le_add (c2 i j) ((abs_add_le _ _).trans (add_le_add (w991243 i j)
        ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
          (w954770 (w954770 (A := transpose _) (fun i k => w780697 k i) w521249) y2 i j)
          (w954770 (w954770 (A := yᵀ) (fun i k => y2 k i) w521249) w780697 i j))) (abs_nonneg _))))))).trans
        (w299695.w117147 (k := 1) hR (by repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775))
  clear_value x₀
  clear K2 K1 K0 hξ hx w476996
  obtain ⟨Q, w413276, w565278⟩ : ∃ Q, w299695.E 14 (w299695.E 2 R) ≤ Q ∧ Q ≤ w299695.E 16 R := ⟨_, le_rfl, (w299695.w579519 14 2 R).le⟩
  have w828684 : 0 < Q * Q := _root_.mul_self_pos.2 (lt_of_lt_of_le (by norm_num) (((hR.E 2).E 14).mono w413276)).ne'
  have w678882 := w299695.w633640 2 R
  have w007793 := fun e (he : e ≤ R) P (hP : IsHomogeneous P e) h y ε => w671179 f w747348 w209527 G l cn lv
    ⟨w785716.1.trans w678882, w785716.2.trans w678882⟩ (A.mono w678882) w841755 hP (he.trans w678882) w₀ _ box w413276 h (y := y) (ε := ε)
  have s1 : Fintype.card (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (Q * Q + 1)) ≤ w299695.E 17 R := w299695.v791119 (k := 16) hR (by
    simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]; have := w299695.up (k := 16) w450000; have := w299695.up (k := 16) w456038; have := w299695.up (k := 16) w475049; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775)
  have s2 : 2 * (Q * Q) * q ≤ w299695.E 17 R := w299695.v791119 (k := 16) hR (by have := w299695.w718892 16 w087246; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775)
  have w624511 : (Fintype.card (w613553 g) * (Fintype.card (w613553 g) * ((Q * Q : ℕ) * w299695.E 2 R * ((Q * Q : ℕ) * w299695.E 2 R))) : ℝ) ≤
    w299695.E 17 R := w299695.w117147 (k := 16) hR (by have := w299695.up (k := 16) io; have := w299695.up (k := 16) (le_refl (w299695.E 2 R)); repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775)
  exact ⟨_, _, s1, Nat.mul_pos (Nat.mul_pos two_pos w828684) q0, s2, w863695 f w747348 w166225 (Nat.cast_ne_zero.2 w828684.ne') w223984 c1 d1 d2 a2 (e2 ℝ)
    (w066881 ℂ) w398963 w081994 rel t1 hw box w007793 w624511⟩

end w056784.w675311

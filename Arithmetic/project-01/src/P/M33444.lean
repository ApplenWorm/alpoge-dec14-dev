import P.M01580
import P.M65432
import P.M89907

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.T
open w901613.K
open E291425 (w687479)
open MvPolynomial hiding funext
open Matrix
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (v954643 K N)}

def w497977 (φ : ℕ → ℕ) : Prop := ∃ c, ∀ e, 2 ≤ e → φ e ≤ e ^ c
namespace w497977
variable {φ ψ : ℕ → ℕ}
theorem const (a : ℕ) : w497977 fun _ => a := ⟨a, fun _ h => (Nat.lt_pow_self h).le⟩
theorem v011996 : w497977 fun e => e := ⟨1, fun _ _ => (pow_one _).ge⟩
theorem mul : w497977 φ → w497977 ψ → w497977 fun e => φ e * ψ e := fun ⟨a, h⟩ ⟨b, h'⟩ =>
  ⟨a + b, fun e c => pow_add e a b ▸ Nat.mul_le_mul (h e c) (h' e c)⟩
theorem pow (n : ℕ) : w497977 φ → w497977 fun e => φ e ^ n := fun ⟨a, h⟩ =>
  ⟨a * n, fun e c => pow_mul e a n ▸ Nat.pow_le_pow_left (h e c) n⟩
theorem add : w497977 φ → w497977 ψ → w497977 fun e => φ e + ψ e := fun ⟨a, h⟩ ⟨b, h'⟩ => ⟨a + b + 1, fun e c => by
  have := (h e c).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := (h' e c).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (e ^ (a + b)) c
  rw [pow_succ]; beta_reduce; omega⟩
end w497977

def w975834 (x : v954643 K N) : Fin N → K := fun l => x l.succ / x 0
theorem w126793 {x : v954643 K N} (h : x 0 ≠ 0) : v080706 (w975834 x) = (x 0)⁻¹ • x :=
  funext (Fin.cases (inv_mul_cancel₀ h).symm fun _ => div_eq_inv_mul _ _)
theorem w883293 (s : K →+* L) (a : Fin N → K) : v080706 (s ∘ a) = s ∘ v080706 a := funext (Fin.cases (map_one s).symm fun _ => rfl)
theorem w932517 (s : K →+* L) (x : v954643 K N) : w975834 (s ∘ x) = s ∘ w975834 x := funext fun _ => (map_div₀ s _ _).symm
theorem w100090 {c : K} (h : c ≠ 0) (x : v954643 K N) : w975834 (c • x) = w975834 x := funext fun _ => mul_div_mul_left _ _ h
theorem w708502 (a : Fin N → K) : v080706 a ≠ 0 := fun z => one_ne_zero (congrFun z 0)
theorem w384783 [CharZero K] {A : MvPolynomial (Fin N) K} (h : A.totalDegree ≤ m) : ∃ G : v514832 K N, G.IsHomogeneous m ∧
    (A ≠ 0 → G ≠ 0) ∧ ∀ x, x 0 ≠ 0 → eval x G = x 0 ^ m * eval (w975834 x) A := by
  have u : (∑ i ∈ Finset.range (A.totalDegree + 1), MvPolynomial.X 0 ^ (m - i) * rename Fin.succ (homogeneousComponent i A) :
      v514832 K N).IsHomogeneous m := IsHomogeneous.sum _ _ _ fun i a => by
    have := (isHomogeneous_X_pow (R := K) (0 : Fin (N + 1)) (m - i)).mul
      ((homogeneousComponent_isHomogeneous i A).rename_isHomogeneous (f := Fin.succ))
    rwa [Nat.sub_add_cancel ((Nat.le_of_lt_succ (Finset.mem_range.1 a)).trans h)] at this
  generalize hG : (∑ i ∈ _, _ : v514832 K N) = G at u
  have v : ∀ a, eval (v080706 a) G = eval a A := fun a => by
    conv_rhs => rw [← sum_homogeneousComponent A]
    rw [← hG, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, eval_X, eval_rename]
    exact (congrArg (· * _) (one_pow _)).trans (one_mul _)
  exact ⟨G, u, fun n z => n (MvPolynomial.funext fun a => by rw [← v, z, map_zero, map_zero]), fun x n => by
    rw [← v, ← v565175 u, w126793 n, smul_inv_smul₀ n]⟩
theorem w415660 (s : K →+* L) {H : v514832 L N} (h : H.IsHomogeneous m) (n : H ≠ 0) : w932892 m X fun x => eval (s ∘ x) H ≠ 0 := by
  obtain ⟨μ, hμ⟩ := ne_zero_iff.1 n
  obtain ⟨φ, Φ, a, -, b⟩ := w514124 (σ := Fin (N + 1)) s hμ
  exact ⟨Φ H, m, ne_zero_iff.2 ⟨μ, (b H).1 μ ▸ a⟩, (b H).2.1 m h, le_rfl, fun x _ z w => z (by rw [(b H).2.2, w, map_zero])⟩
theorem w096414 : w932892 1 X fun x => x 0 ≠ 0 :=
  ⟨_, 1, X_ne_zero 0, isHomogeneous_X _ _, le_rfl, fun _ _ z => by simpa using z⟩
theorem w291096 [CharZero L] (s : K →+* L) {A : MvPolynomial (Fin N) L} (h : A.totalDegree ≤ m) (n : A ≠ 0) :
    w932892 m X fun x => x 0 ≠ 0 → eval (s ∘ w975834 x) A ≠ 0 :=
  let ⟨_, a, b, c⟩ := w384783 h
  (w415660 s a (b n)).mono le_rfl subset_rfl fun x _ z w =>
    w932517 s x ▸ right_ne_zero_of_mul (c (s ∘ x) ((map_ne_zero s).2 w) ▸ z)
section
variable {σ : K →+* w687479} {f : v838904 K N e} {g : E291425.v838904 w687479 N}
theorem w141235 (σ : K →+* w687479) (f : v838904 K N e) (h : 0 < e) : ∃ g, Lift σ f g :=
  ⟨⟨(f.map σ).F, e, h, (f.map σ).hom, fun _ a => by_contra fun n => (f.map σ).w928304 n (funext a)⟩, rfl, fun _ => rfl⟩
theorem w065754 (h : Lift σ f g) (x : v954643 K N) : g.v987712 (σ ∘ x) = σ ∘ f.v089970 x :=
  funext fun i => (congrArg _ (h.2 i)).trans (w011741 σ _ x)
theorem w265202 (h : Lift σ f g) (a : Fin N → K) : den g (σ ∘ a) = σ (f.v089970 (v080706 a) 0) := by
  rw [den, w883293, w065754 h]; rfl
theorem w792193 (h : Lift σ f g) (a : Fin N → K) : v089970 g (σ ∘ a) = σ ∘ w975834 (f.v089970 (v080706 a)) := by
  rw [← w932517, ← w065754 h, ← w883293]; rfl
theorem w729355 {s : K →+* L} {j : L →+* w687479} (h : Lift (j.comp s) f g) : Lift j (f.map s) g :=
  ⟨h.1, fun i => (h.2 i).trans (map_map _ _ _).symm⟩
end
variable [NumberField K]
theorem w187101 (H : w686478) (σ : K →+* w687479) (a : Fin N → K) : v679732 (σ ∘ a) = ht (v080706 a) := by rw [v679732, w883293, H.1, ht]
theorem w951520 (H : w686478) (σ : K →+* w687479) {x : v954643 K N} (h : x 0 ≠ 0) : v679732 (σ ∘ w975834 x) = ht x := by
  rw [w187101 H, w126793 h]; exact w406690 _ (inv_ne_zero h)
def w510753 (σ : K →+* w687479) : IntermediateField ℚ w687479 := σ.toRatAlgHom.fieldRange
theorem w406813 (σ : K →+* w687479) : finrank ℚ (w510753 σ) = finrank ℚ K :=
  (AlgEquiv.ofInjectiveField σ.toRatAlgHom).toLinearEquiv.finrank_eq.symm
theorem w359148 (σ : K →+* w687479) : FiniteDimensional ℚ (w510753 σ) :=
  Module.finite_of_finrank_pos (w406813 σ ▸ Module.finrank_pos)
theorem w026814 {ι : Type} [Fintype ι] (σ : K →+* w687479) (a : ι → w687479) : ∃ (L : Type) (_ : Field L) (_ : NumberField L)
    (j : L →+* w687479) (s : K →+* L) (x : ι → L), j.comp s = σ ∧ j ∘ x = a :=
  have := w359148 σ
  ⟨↥(w510753 σ ⊔ IntermediateField.adjoin ℚ (Set.range a)), inferInstance, NumberField.of_module_finite ℚ _, algebraMap _ _,
    σ.codRestrict _ fun t => (le_sup_left : w510753 σ ≤ _) ⟨t, rfl⟩,
    fun i => ⟨a i, (le_sup_right : _ ≤ w510753 σ ⊔ _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)⟩, rfl, rfl⟩

theorem w606759 (H : w686478) : w056619 := by
  intro N
  have p : w497977 fun e => w901613.X.w841755 N e + e := ((w497977.const _).mul (w497977.v011996.mul ((w497977.const _).mul (w497977.v011996.pow N)))).add w497977.v011996
  obtain ⟨c, hc⟩ := (w497977.const 2).mul (p.add ((w497977.const 4).mul
    (((w497977.const ((N + 1) ^ 2)).mul ((p.add (w497977.const 1)).pow (N + 1))).pow 2)))
  refine ⟨c, fun K _ _ e f X Y U e2 w383021 h a b w902116 σ g w384715 z z0 => ?_⟩
  replace hc : 2 * (w901613.X.w841755 N e + e + w220534 N (w901613.X.w841755 N e + e)) ≤ e ^ c := hc e e2
  obtain ⟨L, _, _, j, s, z, rfl, rfl⟩ := w026814 σ z
  replace w384715 := w729355 w384715
  rw [w265202 w384715, map_ne_zero] at z0
  rw [w792193 w384715, w951520 H _ z0, w187101 H]
  refine (w268343 (m := w901613.X.w841755 N e) (fun i => by
      obtain ⟨A, -, w⟩ := w901613.X.w626225 (f.map s) (by omega) (Nat.le_add_right _ _) (isHomogeneous_X_pow i _)
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨A, w.symm⟩) (h.map s)
    ((w611470 s).2 (w902116.mono (by omega) subset_rfl)) (a.map s) (b.map s) (w708502 z)).trans (add_le_add_right ?_ _)
  have : (2 * w220534 N (w901613.X.w841755 N e + e) : ℝ) ≤ e ^ c := by exact_mod_cast le_trans (by omega) hc
  nlinarith [Nat.cast_nonneg (α := ℝ) (w220534 N (w901613.X.w841755 N e + e))]

end w901613.T

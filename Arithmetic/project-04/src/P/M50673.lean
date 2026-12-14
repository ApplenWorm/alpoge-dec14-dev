module

public import P.M33392
public import P.M64209
import P.M26866

@[expose] public section

open scoped ENNReal
noncomputable section
namespace w357961.w257410
open v747052 v747052.Sub
variable (A : v746865) {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem w333452 [DecidableEq ι] {q : ℤ} (hq : q ≠ 0) {X : (A.pl ℓ).T.tov747052.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) :
    X ⊓ v663963 (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  have hK := (A.pl ℓ).T.w088030 (q • (1 : Matrix ι ι ℤ)) X hX ⊥ ((A.pl ℓ).T.bot_mem' ι)
  refine le_bot_iff.1 ((w512231 (padicValInt ℓ q) hK ((A.pl ℓ).T.bot_mem' ι)).1 ?_)
  rw [← A.w282760 ℓ _ hK q hq, w831405]
  exact v750146.2 inf_le_right
theorem w603125 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X : (A.pl ℓ).T.tov747052.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ v663963 t ⊥ = ⊥ := by
  classical
  obtain ⟨s, q, hq, e⟩ := w976084 ht
  refine le_bot_iff.1 ((inf_le_inf_left X ?_).trans (w333452 A ℓ hq hX).le)
  rw [← e, ← v915491]
  exact v698166 t bot_le
theorem w968431 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X Y : (A.pl ℓ).T.tov747052.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) (hY : Y ∈ (A.pl ℓ).T.C ι) :
    (A.pl ℓ).T.rel (X.map t) (Y.map t) = (A.pl ℓ).T.rel X Y :=
  (A.pl ℓ).T.w697291 t (w603125 A ℓ ht (((A.pl ℓ).T.C ι).sup_mem hX hY))

variable [DecidableEq ι]
theorem w758931 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : Function.Injective p.mulVec := fun v w h =>
  sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hp (by rw [Matrix.mulVec_sub, h, sub_self]))
theorem w062679 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {Y : (A.pl ℓ).T.tov747052.Sub ι} (hY : Y ∈ (A.pl ℓ).T.C ι)
    (h : Y ≤ (A.pl ℓ).T.o.pow ι) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (Y.map p) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) + (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) Y := by
  rw [(A.pl ℓ).T.rel_add (v146988 p h) (w458927 p _),
    w968431 A ℓ (w758931 hp) (w909028 _) hY]
theorem w441174 {q : ℤ} (hq : q ≠ 0) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow Unit)
    (((A.pl ℓ).T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ))) = (padicValInt ℓ q : ℕ) := by
  rw [A.w282760 ℓ _ (w909028 _) q hq, w594099 _ (Nat.cast_nonneg _)]
  simp
theorem w417942 {R : Type} [CommRing R] {M : v747052.{0} R} (U : M.Sub Unit) (i : ι) (q : R) :
    (pow ι U).map (Matrix.diagonal (Function.update 1 i q)) =
      pow ι U ⊓ ((pow Unit U).map (q • (1 : Matrix Unit Unit R))).v663963 (w051120 R fun _ => i) := by
  have hact : ∀ x : ι → M.W,
      v089970 M.W (Matrix.diagonal (Function.update 1 i q)) x = Function.update x i (q • x i) := fun x => by
    funext k
    by_cases hk : k = i <;> simp [w830422, Matrix.diagonal_apply, hk]
  refine le_antisymm (le_inf (w458927 _ _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun _ => x i, v998217.2 fun _ => v998217.1 hx i, ?_⟩
    funext u
    simp [w744018, v834731, w120907, hact]
  · rintro y ⟨hy, z, hz, e⟩
    refine ⟨Function.update y i (z ()), v998217.2 fun k => ?_, ?_⟩
    · by_cases hk : k = i
      · simpa [hk] using v998217.1 hz ()
      · simpa [hk] using v998217.1 hy k
    · have := congrFun e ()
      simp only [w744018, v834731, w120907, Pi.smul_apply] at this
      simp [hact, this]
theorem w660854 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) = (padicValInt ℓ p.det : ℕ) := by
  have := Fact.mk ℓ.2
  have hmul : ∀ a b : Matrix ι ι ℤ, a.det ≠ 0 →
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map (a * b)) =
        (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map a) +
          (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map b) := fun a b ha => by
    rw [← v708928, w062679 A ℓ ha ((A.pl ℓ).T.w944867 b _ (w909028 _)) (w458927 b _)]
  refine w483184 (fun p => (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) =
    (padicValInt ℓ p.det : ℕ)) ?_ (fun i q hq => ?_) (fun i j c hij => ?_) (fun a b ha hb h h' => ?_)
    (fun c a hc ha h h' => ?_) hp
  · simp [Sub.v117787, w924590.w616425]
  · have hsplit : w051120 ℤ (fun _ : Unit => i) * (w051120 ℤ fun _ : Unit => i).transpose = 1 :=
      w619555 (Function.injective_of_subsingleton _)
    rw [w417942, w924590.w961613, ← w924590.v817723, v836588 hsplit, w441174 A ℓ hq]
    simp [Finset.prod_update_of_mem]
  · have hinv : Matrix.transvection i j c * Matrix.transvection i j (-c) = 1 := by
      rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero]
    simp [v836588 hinv, w924590.w616425, Matrix.det_transvection_of_ne i j hij]
  · rw [hmul a b ha, h, h', Matrix.det_mul, padicValInt.mul ha hb, Nat.cast_add]
  · have hc' : (c • (1 : Matrix ι ι ℤ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ hc
    rw [← one_mul a, ← smul_mul_assoc, hmul _ a hc', h, Matrix.det_mul, padicValInt.mul hc' ha, Nat.cast_add] at h'
    exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).1 h'

end w357961.w257410

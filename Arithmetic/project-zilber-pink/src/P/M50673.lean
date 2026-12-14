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

theorem w333452 [DecidableEq ι] {q : ℤ} (hq : q ≠ 0) {X : (A.pl ℓ).T.tov747052.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ v663963 (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  have h0 := (A.pl ℓ).T.bot_mem' ι
  have hK := (A.pl ℓ).T.w088030 (q • (1 : Matrix ι ι ℤ)) X hX ⊥ h0
  refine le_bot_iff.1 ((w512231 (padicValInt ℓ q) hK h0).1 ?_)
  rw [← A.w282760 ℓ _ hK q hq, w831405]
  exact (v146988 _ inf_le_right).trans (v142627 _ _)

theorem w603125 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec)
    {X : (A.pl ℓ).T.tov747052.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ v663963 t ⊥ = ⊥ := by
  classical
  obtain ⟨s, q, hq, hst⟩ := w976084 ht
  refine le_bot_iff.1 ((inf_le_inf_left X ?_).trans (w333452 A ℓ hq hX).le)
  rw [← hst, ← v915491]
  exact v698166 t bot_le

theorem w968431 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec)
    {X Y : (A.pl ℓ).T.tov747052.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) (hY : Y ∈ (A.pl ℓ).T.C ι) :
    (A.pl ℓ).T.rel (X.map t) (Y.map t) = (A.pl ℓ).T.rel X Y :=
  (A.pl ℓ).T.w697291 t (w603125 A ℓ ht (((A.pl ℓ).T.C ι).sup_mem hX hY))

variable [DecidableEq ι]
theorem w758931 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : Function.Injective p.mulVec := by
  intro v w h
  by_contra hvw
  refine hp (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v - w, sub_ne_zero.2 hvw, ?_⟩)
  rw [Matrix.mulVec_sub, h, sub_self]

theorem w062679 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {Y : (A.pl ℓ).T.tov747052.Sub ι}
    (hY : Y ∈ (A.pl ℓ).T.C ι) (h : Y ≤ (A.pl ℓ).T.o.pow ι) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (Y.map p) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) +
        (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) Y := by
  rw [(A.pl ℓ).T.rel_add (v146988 p h) (w458927 p _),
    w968431 A ℓ (w758931 hp) (w909028 _) hY]

theorem w441174 {q : ℤ} (hq : q ≠ 0) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow Unit)
    (((A.pl ℓ).T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ))) = (padicValInt ℓ q : ℕ) := by
  rw [A.w282760 ℓ _ (w909028 _) q hq, w594099 _ (Nat.cast_nonneg _)]
  simp

theorem w417942 {R : Type} [CommRing R] {M : v747052.{0} R} (U : M.Sub Unit) (i : ι)
    (q : R) :
    (pow ι U).map (Matrix.diagonal (Function.update 1 i q)) =
      pow ι U ⊓ ((pow Unit U).map (q • (1 : Matrix Unit Unit R))).v663963 (w051120 R fun _ => i) := by
  have hd : ∀ x : ι → M.W, v089970 M.W (Matrix.diagonal (Function.update 1 i q)) x =
      fun k => Function.update (1 : ι → R) i q k • x k := fun x => funext fun k => by
    simp [w830422, Matrix.diagonal_apply, ite_smul]
  refine w998530 fun y => ⟨?_, fun ⟨hy, u, hu, e⟩ => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨w458927 _ U ⟨x, hx, rfl⟩, fun _ => x i, v998217.2 fun _ => v998217.1 hx i, ?_⟩
    funext; simp [w744018, w120907, hd]
  · refine ⟨Function.update y i (u ()), v998217.2 fun k => ?_, funext fun k => ?_⟩
    · by_cases hk : k = i
      · subst hk; simpa using v998217.1 hu ()
      · simpa [hk] using v998217.1 hy k
    · by_cases hk : k = i
      · subst hk; simpa [hd, w744018, w120907] using congrFun e ()
      · simp [hd, hk]

theorem w660854 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) =
      (padicValInt ℓ p.det : ℕ) := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  let f (a : Matrix ι ι ℤ) := (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map a)
  have split (a b : Matrix ι ι ℤ) (ha : a.det ≠ 0) : f (a * b) = f a + f b := by
    simp only [f]
    rw [← v708928, (A.pl ℓ).T.rel_add (v146988 a (w458927 b _)) (w458927 a _),
      w968431 A ℓ (w758931 ha) (w909028 _)
        ((A.pl ℓ).T.w944867 b _ (w909028 _))]
  refine w483184 (fun a => f a = (padicValInt ℓ a.det : ℕ)) ?_ (fun i q hq => ?_)
    (fun i j c hij => ?_) (fun a b ha hb w986238 w779527 => ?_) (fun c a hc ha w382967 w915956 => ?_) hp
  · simp [f, (A.pl ℓ).T.w644840]
  · simp only [f]
    rw [w417942, (A.pl ℓ).T.w961613, ← (A.pl ℓ).T.v817723,
      Sub.v836588 (w619555 fun _ _ _ => Subsingleton.elim _ _), w441174 A ℓ hq]
    simp [Matrix.det_diagonal, Finset.prod_update_of_mem]
  · have e : Matrix.transvection i j c * Matrix.transvection i j (-c) = 1 := by
      simp [Matrix.transvection_mul_transvection_same, hij]
    simp [f, Sub.v836588 e, (A.pl ℓ).T.w644840, Matrix.det_transvection_of_ne i j hij]
  · rw [split a b ha, w986238, w779527, Matrix.det_mul, padicValInt.mul ha hb, Nat.cast_add]
  · have h1 : (c • (1 : Matrix ι ι ℤ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]; exact pow_ne_zero _ hc
    rw [← Matrix.one_mul a, ← Matrix.smul_mul, split _ _ h1, w382967, Matrix.det_mul,
      padicValInt.mul h1 ha, Nat.cast_add] at w915956
    exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).1 w915956

end w357961.w257410

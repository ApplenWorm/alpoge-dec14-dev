module
public import P.M82276
public import P.M52649
public import P.M17391
public import P.M75330
public import P.M08063
public import P.M44372
public import P.M39921
public import P.M08946
public import P.M08306
public import P.M42149
public import P.M45982
public import P.M13029

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w548397
open w883580.v088177

section w116301
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : w178017 L} {κ : ℕ} {ω : v052466} {g : w566519} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA w563421 : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {β : L ≃ₐ[ℚ] L}

theorem w149376 (w907243 : w.w911064 κ ω g Lp m h k Y ℓ S G wd) :
    (1 : ℝ) ≤ m ∧ ℓ ≤ m ∧ (m : ℝ) ^ 3 ≤ S ∧ (m : ℝ) ^ 3 ≤ wd ∧ ((2 : ℝ) ^ h) ^ 2 ≤ S :=
  w883580.w548397.w149376 w907243.1

theorem w943244 (w907243 : w.w911064 κ ω g Lp m h k Y ℓ S G wd) :
    ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ ≤ G :=
  w883580.w548397.w943244 w907243.1

theorem w794981 (w907243 : w.w911064 κ ω g Lp m h k Y ℓ S G wd) {ι : Type} [Fintype ι]
    {a : Nat.Primes → ι → ℕ → ℝ → ℝ≥0} (hc : (Fintype.card ι : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2)
    (hst : ∀ P ∈ ω.S, ∀ x, w849085 (2 * m) (a P x)) (hle : ∀ P x i μ, (a P x i μ : ℝ) ≤ 1) :
    w263960 ω S (2 * m) a :=
  w883580.w548397.w794981 w907243.1 hc hst hle

theorem w055547 (w907243 : w.w911064 κ ω g Lp m h k Y ℓ S G wd)
    (hT : w760944 g Lp m (2 ^ h) k wd r iA w563421) (w105730 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : w755899 κ ω m ℓ S wd (2 * m) q)
    (H : ∀ α : Fin (2 ^ h), w.v753664 ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
          (v117186 (2 ^ h) a (w698318 m k wd (r α) μ i / w039292 (w592532 m))).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹) :
    w.v753664 ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) i μ =>
              (v117186 (2 ^ h) (w105730 x).2 (w698318 m k wd (r (w105730 x).1) μ i / w039292 (w592532 m))).toNNReal) β
        (fun _ => q) ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, w721472, w001722⟩ := w149376 w907243
  have w807260 : 0 ≤ wd := le_trans (by positivity) w721472
  have w122429 : 0 ≤ 200 * ℓ := by linarith [w907243.1.w378657]
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have w757326 := w943244 w907243
  have hB1 : (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    refine le_trans ?_ w757326
    have : 0 ≤ (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ := by positivity
    nlinarith
  have hcast : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; rfl
  have w662413 : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ =
      (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have w234193 : ∑ _a : Fin (2 ^ h), ((m : ℝ) ^ 30)⁻¹ = (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hBs : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    rw [w662413]; refine le_trans (le_of_eq ?_) w757326; ring
  have he : ((m : ℝ) ^ 30)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have w681908 : ∀ (α : Fin (2 ^ h)) (P : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ),
      (((v117186 (2 ^ h) a (w698318 m k wd (r α) μ i / w039292 (w592532 m))).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    intro α P a i μ
    have : v117186 (2 ^ h) a (w698318 m k wd (r α) μ i / w039292 (w592532 m)) ≤ 1 := by
      unfold v117186; exact min_le_left _ _
    simpa using this
  have w774804 : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by rw [hcast]; exact w001722
  have w728137 := w178017.v753664.v227210 (w := w) w907243.w219248 (n := 2 * m) (A := 2 ^ h) w774804 (β := β)
    (s := fun α (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
      (v117186 (2 ^ h) a (w698318 m k wd (r α) μ i / w039292 (w592532 m))).toNNReal)
    (q := fun _ _ => q) (B := fun _ => (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ)
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) (fun _ => hB1) hBs (fun _ => he)
    (fun α _ _ a => w883580.w548397.w554089 hT α a) w681908
    (w907243.w949667 hq w907243.v582706 _).1 H
  have hst : w263960 ω S (2 * m) (fun (_ : Nat.Primes) (x : Fin (2 ^ h) × Fin (2 ^ h)) i μ =>
      (v117186 (2 ^ h) x.1 (w698318 m k wd (r x.2) μ i / w039292 (w592532 m))).toNNReal) := by
    refine w794981 w907243 ?_ (fun _ _ x => w883580.w548397.w554089 hT x.2 x.1)
      (fun P x => w681908 x.2 P x.1)
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; rw [sq]
  have w795422 := w230065.w912861 (w := w) ((Equiv.prodComm _ _).trans w105730.symm) (q := fun _ : σ => q)
    (p := fun _ => q) (fun _ => rfl)
    (a' := fun (_ : Nat.Primes) (x : σ) i μ =>
      (v117186 (2 ^ h) (w105730 x).2 (w698318 m k wd (r (w105730 x).1) μ i / w039292 (w592532 m))).toNNReal)
    hst (fun P _ y => by simp [Equiv.prodComm]) w728137
  refine w230065.w463491 w795422 ?_ ?_
  · rw [w662413]
  · rw [w234193]

theorem w853585 (w907243 : w.w911064 κ ω g Lp m h k Y ℓ S G wd)
    (hT : w760944 g Lp m (2 ^ h) k wd r iA w563421) (w105730 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : w755899 κ ω m ℓ S wd (2 * m) q)
    (H : ∀ x : σ, w.v753664 ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) =>
        (w347701 hT (w105730 x).1 (w105730 x).2 (w105730 x).1.isLt).w114037 Lp) β (fun _ => q) (m * wd)
        ((m : ℝ) ^ 38)⁻¹) :
    w.v753664 ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) =>
        (w347701 hT (w105730 x).1 (w105730 x).2 (w105730 x).1.isLt).w114037 Lp) β (fun _ => q)
      (Fintype.card σ * (m * wd) + S ^ 31) (Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, w721472, w001722⟩ := w149376 w907243
  have w807260 : 0 ≤ wd := le_trans (by positivity) w721472
  have w848464 : (1 : ℝ) ≤ (200 * ℓ) ^ κ := one_le_pow₀ (by linarith [w907243.1.w378657])
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have w757326 := w943244 w907243
  have hcard : (Fintype.card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_congr w105730, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hsum : ∑ _x : σ, (m : ℝ) * wd = Fintype.card σ * (m * wd) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w234193 : ∑ _x : σ, ((m : ℝ) ^ 38)⁻¹ = Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hBs : ∑ _x : σ, (m : ℝ) * wd ≤ G := by
    rw [hsum, hcard]
    refine le_trans ?_ w757326
    have h0 : 0 ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) := by positivity
    calc ((2 : ℝ) ^ h) ^ 2 * (m * wd) = ((2 : ℝ) ^ h) ^ 2 * (m * wd) * 1 * 1 := by ring
      _ ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) * m * (200 * ℓ) ^ κ := by gcongr
      _ = ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ := by ring
  have hB : (m : ℝ) * wd ≤ G := by
    refine le_trans ?_ hBs
    rw [hsum, hcard]
    have : (1 : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2 := one_le_pow₀ hA1
    have h0 : 0 ≤ (m : ℝ) * wd := by positivity
    nlinarith
  have he : ((m : ℝ) ^ 38)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have hσ : (Fintype.card σ : ℝ) ≤ S := hcard ▸ w001722
  have hsg := w178017.v753664.w411200 (w := w) w907243.w219248 (n := 2 * m) hσ (β := β)
    (s := fun x (_ : Nat.Primes) => (w347701 hT (w105730 x).1 (w105730 x).2 (w105730 x).1.isLt).w114037 Lp)
    (q := fun _ => q) (B := fun _ => (m : ℝ) * wd) (e := fun _ => ((m : ℝ) ^ 38)⁻¹)
    (fun _ => hB) hBs (fun _ => he) (fun x _ _ => w883580.w548397.w511936 hT (w105730 x).1 (w105730 x).2)
    (fun x _ d μ => by exact_mod_cast w883580.w548397.w803384 _ Lp d μ)
    (w907243.w949667 hq w907243.v582706 σ).1 H
  refine w230065.w463491 hsg ?_ ?_
  · rw [hsum]
  · rw [w234193]

end w116301

end w548397

end w883580.Field.v690086

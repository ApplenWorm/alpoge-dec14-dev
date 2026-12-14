import P.M42161

section

noncomputable section
namespace w403962.w820376.w057328
open MvPolynomial w548559 w357961.w560388.w846893
open Fintype (card)

private theorem w718660 {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a b : ℕ} {P : MvPolynomial σ R}
    (h : w821299 w a P) (hab : a ≤ b) : w821299 w b P := fun d hd => (h d hd).trans hab

private theorem w716982 {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a b : ℕ} {P Q : MvPolynomial σ R}
    (hP : w821299 w a P) (hQ : w821299 w b Q) : w821299 w (a + b) (P * Q) := by
  classical
  intro d hd
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul P Q hd)
  rw [map_add]
  exact Nat.add_le_add (hP x hx) (hQ y hy)

private theorem w130908 {σ R : Type} [CommSemiring R] (w : σ → ℕ) (v : σ) :
    w821299 w (w v) (X v : MvPolynomial σ R) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single v 1) (1 : R)).support := hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd')]
  simp [Finsupp.weight_apply]

private theorem w838879 {σ R : Type} [CommSemiring R] (w : σ → ℕ) (r : R) :
    w821299 w 0 (C r : MvPolynomial σ R) := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd)]
  simp

private theorem w058288 {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a : ℕ} {P : MvPolynomial σ R}
    (h : w821299 w a P) (k : ℕ) : w821299 w (k * a) (P ^ k) := by
  induction k with
  | zero => simpa using w838879 (R := R) w 1
  | succ k ih => exact w718660 (by rw [pow_succ]; exact w716982 ih h) (by rw [Nat.succ_mul])

private theorem w903087 {σ R α : Type} [CommSemiring R] {w : σ → ℕ} {s : Finset α} {f : α → ℕ}
    {g : α → MvPolynomial σ R} (h : ∀ i ∈ s, w821299 w (f i) (g i)) :
    w821299 w (∑ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w838879 (R := R) w 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact w716982 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private abbrev w271555 (ι : Type) (m : ℕ) : Option ι ⊕ ι → ℕ := fun _ => m + 1

private def w301148 {ι : Type} (m : ℕ) (o : Option ι) : v973332 (w271555 ι m) :=
  ⟨(Sum.inl o, 0), Nat.succ_pos m⟩

private def w289354 {ι : Type} {n m : ℕ} (e : ι ≃ Fin n) : w759676.w979338 n m → v973332
    (w271555 ι m)
  | Sum.inl v => ⟨(Sum.inl (v.1.map e.symm), (v.2 : ℕ)), v.2.isLt⟩
  | Sum.inr i => ⟨(Sum.inr (e.symm i), 0), Nat.succ_pos m⟩

private def w807021 (p : ℕ) {κ : Type} {dep : κ → ℕ} (v : v973332 dep) : ℕ := p ^ v.1.2

private theorem w035960 (p : ℕ) {ι : Type} {n m : ℕ} (e : ι ≃ Fin n) (v :
    w759676.w979338 n m) :
    w807021 p (w289354 e v) = w759676.w112940 p v := by
  rcases v with v | i
  · rfl
  · simp [w807021, w289354, w759676.w112940]

private theorem w318362 {p : ℕ} [Fact p.Prime] {ι : Type} {m : ℕ} (a : v174850 (w271555 ι m)) :
    v957260 p (1 : Option ι ⊕ ι → ℝ) a = (Finsupp.weight (w807021 p) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [v957260, w269440, w807021, w271555, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul,
    smul_eq_mul, Pi.one_apply, one_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

private theorem w695311 {p : ℕ} {K : Type} [Field K] {κ A : Type} [CommRing A] [Algebra K A]
    {dep : κ → ℕ} (z : w300491 p κ A) (v : v973332 dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 := by
  rw [w357961.w560388.w846893.ev, aeval_X]

private theorem w194685 {p : ℕ} {K : Type} [Field K] {κ A : Type} [CommRing A] [Algebra K A]
    {dep : κ → ℕ} (z : w300491 p κ A) (r : K) : ev K dep z (C r) = algebraMap K A r := by
  rw [w357961.w560388.w846893.ev, aeval_C]

private theorem w394340 {p : ℕ} {K : Type} [Field K] {κ A τ : Type} [CommRing A]
    [Algebra K A] {dep : κ → ℕ} (z : w300491 p κ A) (g : τ → v973332 dep) (r : MvPolynomial τ K) :
    ev K dep z (rename g r) = aeval (fun i => (z (g i).1.1).coeff (g i).1.2) r := by
  rw [w357961.w560388.w846893.ev, aeval_rename]
  rfl

private theorem w833075 {p : ℕ} [Fact p.Prime] {A ι : Type} [CommRing A] {n m : ℕ}
    (e : ι ≃ Fin n) (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A) (v :
        w759676.w979338 n m) :
    ((Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (w289354 e v).1.1).coeff (w289354 e v).1.2 =
      w759676.w398704 p u (fun i => u' (e.symm i)) (fun i => t (e.symm i)) v := by
  rcases v with ⟨o, j⟩ | i
  · cases o <;> rfl
  · simp [w289354, w759676.w398704, WittVector.teichmuller_coeff_zero]

private theorem w332148 {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (x : WittVector p A)
    (k : ℕ) :
    (x ^ k).coeff 0 = x.coeff 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

private def w970794 (P : ℕ) (c : ℤ) (k : ℕ) : ℕ := c.toNat * (P + k) + (-c).toNat * (P - k)

private theorem w615881 {P k : ℕ} (c : ℤ) (hk : k ≤ P) : w970794 P c k ≤ 2 * P * c.natAbs := by
  rw [w970794, ← Int.toNat_add_toNat_neg_eq_natAbs]
  calc c.toNat * (P + k) + (-c).toNat * (P - k) ≤ c.toNat * (2 * P) + (-c).toNat * (2 * P) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
    _ = 2 * P * (c.toNat + (-c).toNat) := by ring

private theorem w443912 {A : Type} [CommRing A] (a x b : A) (c : ℤ) {P k : ℕ} (hk : k ≤ P)
    (h : x * a ^ (-c).toNat = a ^ c.toNat * b) :
    a ^ (P * c.natAbs) * x ^ k = a ^ w970794 P c k * b ^ k := by
  rw [← Int.toNat_add_toNat_neg_eq_natAbs, w970794]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  rcases le_total 0 c with hc | hc
  · have h0 : (-c).toNat = 0 := by omega
    rw [h0, pow_zero, mul_one] at h
    rw [h0, h]
    ring
  · have h0 : c.toNat = 0 := by omega
    rw [h0, pow_zero, one_mul] at h
    rw [h0, ← h]
    ring

private def w145498 (K : Type) [Field K] {ι : Type} {n : ℕ} (m P : ℕ) (e : ι ≃ Fin n)
    (c : Fin n → ℤ) (r : MvPolynomial (Fin n) K) : v129527 K (w271555 ι m) :=
  ∑ a ∈ r.support, C (r.coeff a) * ∏ i, X (w301148 m none) ^ w970794 P (c i) (a i) *
    X (w301148 m (some (e.symm i))) ^ a i

private theorem w181606 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι A : Type}
    [CommRing A] [Algebra K A] {n : ℕ} (m : ℕ) (e : ι ≃ Fin n) (c : Fin n → ℤ)
    (r : MvPolynomial (Fin n) K)
    (hr : r ∈ w438135 p K n m) (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A)
    (x : Fin n → A)
    (h : ∀ i, x i * u.coeff 0 ^ (-c i).toNat = u.coeff 0 ^ (c i).toNat * (u' (e.symm i)).coeff 0) :
    ev K (w271555 ι m)
        (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (w145498 K m (p ^ m) e c r) = u.coeff 0 ^ (p ^ m * ∑ i, (c i).natAbs) * aeval x r := by
  have hsupp : ∀ a ∈ r.support, ∀ i, a i ≤ p ^ m := fun a ha => hr (Finset.mem_coe.mpr ha)
  conv_rhs => rw [r.as_sum]
  rw [map_sum, Finset.mul_sum, w145498, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [map_mul, map_prod, map_pow, w695311, w194685, aeval_monomial]
  simp only [w301148, Sum.elim_inl, Option.elim_none, Option.elim_some]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finset.mul_sum,
    ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (w443912 _ _ _ _ (hsupp a ha i) (h i)).symm

private theorem w563884 {p : ℕ} {K : Type} [Field K] {ι : Type} {n : ℕ} (m : ℕ)
    (e : ι ≃ Fin n) (c : Fin n → ℤ) (r : MvPolynomial (Fin n) K)
    (hr : r ∈ w438135 p K n m) :
    w821299 (w807021 p) (2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m)
      (w145498 K m (p ^ m) e c r) := by
  have hsupp : ∀ a ∈ r.support, ∀ i, a i ≤ p ^ m := fun a ha => hr (Finset.mem_coe.mpr ha)
  have hsum : ∑ i : Fin n, (2 * p ^ m * (c i).natAbs + p ^ m) =
      2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  refine w821299.v078602 fun a ha => ?_
  refine w718660 (w716982 (w838879 _ _) (w903087 (f := fun i => 2 * p ^ m * (c i).natAbs + p ^ m)
    fun i _ => ?_)) (by rw [zero_add, hsum])
  refine w718660 (w716982 (w058288 (w130908 _ _) _) (w058288 (w130908 _ _) _)) ?_
  simp only [w807021, w301148, pow_zero, mul_one]
  exact Nat.add_le_add (w615881 _ (hsupp a ha i)) (hsupp a ha i)

private def w752069 (K : Type) [Field K] {ι : Type} {n : ℕ} (m P N₀ : ℕ) (e : ι ≃ Fin n)
    (c : Fin n → ℤ) (w358701 : MvPolynomial (w759676.w979338 n m) (MvPolynomial (Fin n) K)) :
    v129527 K (w271555 ι m) :=
  X (w301148 m none) ^ N₀ * ∑ b ∈ w358701.support, w145498 K m P e c (w358701.coeff b) *
    ∏ v ∈ b.support, X (w289354 e v) ^ b v

private theorem w149425 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι A : Type}
    [CommRing A] [Algebra K A] {n m : ℕ} (N₀ : ℕ) (e : ι ≃ Fin n) (c : Fin n → ℤ)
    (w358701 : MvPolynomial (w759676.w979338 n m) (MvPolynomial (Fin n) K))
    (w897961 : ∀ b, w358701.coeff b ∈ w438135 p K n m)
    (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A) (x : Fin n → A)
    (h : ∀ i, x i * u.coeff 0 ^ (-c i).toNat = u.coeff 0 ^ (c i).toNat * (u' (e.symm i)).coeff 0) :
    ev K (w271555 ι m)
        (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (w752069 K m (p ^ m) N₀ e c w358701) = u.coeff 0 ^ (N₀ + p ^ m * ∑ i, (c i).natAbs) *
        eval₂ (aeval x).toRingHom
          (w759676.w398704 p u (fun i => u' (e.symm i)) fun i => t (e.symm i)) w358701 := by
  rw [w752069, map_mul, map_pow, w695311, map_sum, eval₂_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, w181606 m e c _ (w897961 b) u u' t x h, map_prod]
  simp only [map_pow, w695311, w833075, w301148, Sum.elim_inl, Option.elim_none,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  ring

private theorem w596288 {p : ℕ} {K : Type} [Field K] {ι : Type} {n m : ℕ} (N₀ κ : ℕ)
    (e : ι ≃ Fin n) (c : Fin n → ℤ) (w358701 : MvPolynomial (w759676.w979338 n m) (MvPolynomial
        (Fin n) K))
    (w897961 : ∀ b, w358701.coeff b ∈ w438135 p K n m) (hW : w821299 (w759676.w112940 p) κ w358701) :
    w821299 (w807021 p) (N₀ + (2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m + κ))
      (w752069 K m (p ^ m) N₀ e c w358701) := by
  refine w716982 (w718660 (w058288 (w130908 _ _) N₀) (by simp [w807021, w301148])) ?_
  refine w821299.v078602 fun b hb => w716982 (w563884 m e c _ (w897961 b)) ?_
  refine w718660 (w903087 fun v _ => w058288 (w130908 _ _) (b v)) ?_
  refine le_of_eq_of_le ?_ (hW b hb)
  simp only [w035960, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]

private theorem w933935 {p : ℕ} {A : Type} [CommRing A] {n m : ℕ} (y : Fin n → A)
    (b : Fin n × Fin m →₀ ℕ) :
    ∏ v ∈ b.support, (y v.1 ^ p ^ (v.2 + 1 : ℕ)) ^ b v = ∏ i, y i ^ Finsupp.weight
        (w759676.w272743 p i) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1
      (fun i _ hi => by simp [w759676.w272743, Ne.symm hi]) (by simp)]
  simp only [w759676.w272743, ↓reduceIte]
  rw [← pow_mul, mul_comm]

private theorem w538579 {p : ℕ} {K : Type} [Field K] {ι A : Type} [Fintype ι]
    [CommRing A] [Algebra K A] {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : w759676.w049458 (MvPolynomial (Fin n) K) n m)
    (hD : ∀ b ∈ q.support, ∀ i, Finsupp.weight (w759676.w272743 p i) b ≤ D * p ^ m) (x : w300491 p
        ι A)
    (x' : Fin n → A) (hx : ∀ i, (x (e.symm i)).coeff 0 * x' i = 1) :
    ev K (fun _ : ι => m + 1) x (w124366 p K e m D q) = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      eval₂ (aeval fun i => (x (e.symm i)).coeff 0).toRingHom
        (fun v => (x (e.symm v.1)).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q := by
  rw [w124366, map_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have key : (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ∏ v ∈ b.support, (x' v.1 ^ p ^ (v.2 + 1 : ℕ)) ^ b v =
      ∏ i, (x (e.symm i)).coeff 0 ^ (D * p ^ m - Finsupp.weight (w759676.w272743 p i) b) := by
    rw [w933935, ← e.symm.prod_comp (fun l => (x l).coeff 0), ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hD b hb i)
    rw [hd, Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← mul_pow, hx, one_pow, one_mul]
  simp only [map_mul, map_prod, map_pow, w695311, w394340]
  simp only [w614688, w203001, mul_pow, Finset.prod_mul_distrib, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  rw [← key]
  ring

private theorem w154248 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}
    [Fintype ι] (e : ι ≃ Fin (card ι)) (m D k : ℕ)
    (q : w759676.w049458 (MvPolynomial (Fin (card ι)) K) (card ι) m)
    (hD : ∀ b ∈ q.support, ∀ i, Finsupp.weight (w759676.w272743 p i) b ≤ D * p ^ m) (c : ι →
        ℤ) (ε N κ N' N₀ : ℕ)
    (hC : w759676.w735239 p K (w438135 p K (card ι) m) κ q (fun i => c (e.symm i)) ε N')
    (hN : N * p ^ m = N₀ + p ^ m * ∑ l, (c l).natAbs + N')
    (hk : κ + N₀ + 2 * (p ^ m * ∑ l, (c l).natAbs) + card ι * p ^ m ≤ k * p ^ m) :
    w529072 p m K (w124366 p K e m D q) D k c ε N := by
  obtain ⟨w358701, w565073, w198660, w897961⟩ := hC
  have hsum : ∑ i, (c (e.symm i)).natAbs = ∑ l, (c l).natAbs :=
    e.symm.sum_comp fun l => (c l).natAbs
  refine ⟨w752069 K m (p ^ m) N₀ e (fun i => c (e.symm i)) w358701, ?_, ?_⟩
  · have hW := w596288 N₀ κ e (fun i => c (e.symm i)) w358701 w565073 w198660
    rw [hsum] at hW
    intro a ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := by
      have := (Fact.out : p.Prime).pos
      positivity
    change v957260 p 1 a ≤ _
    rw [w318362, div_le_iff₀ hp]
    exact_mod_cast (hW a (Finset.mem_coe.mp ha)).trans (by omega)
  · intro A _ _ x u' u t hx hu ht hxu
    have hx' : ∀ i, (x (e.symm i)).coeff 0 * ↑(hx (e.symm i)).unit⁻¹ = 1 :=
      fun i => (hx (e.symm i)).mul_val_inv
    have w378092 : ∀ l, (x l).coeff 0 * u.coeff 0 ^ (-c l).toNat =
        u.coeff 0 ^ (c l).toNat * (u' l).coeff 0 := by
      intro l
      have h0 := hxu l 0 (Nat.succ_pos m)
      rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, w332148,
        w332148] at h0
    have w365541 := w897961 A (aeval fun i => (x (e.symm i)).coeff 0) (fun i => x (e.symm i))
      (fun i => u' (e.symm i)) u (fun i => ↑(hx (e.symm i)).unit⁻¹) (fun i => t (e.symm i)) hx' hu
      (fun i => ht (e.symm i)) (fun i j hj => hxu (e.symm i) j (Nat.lt_succ_of_le hj))
    rw [w538579 e m D q hD x _ hx',
      w149425 N₀ e (fun i => c (e.symm i)) w358701 w565073 u u' t _ (fun i => w378092 (e.symm i)),
      ← w365541, hsum, hN]
    ring

theorem w868579 : w813746 := by
  intro p _ K _ _ hC ι _ _ e l _g m D W q _ w970660 w858299 hV w814094 hqW w003287 e' ε N hK
  obtain ⟨w512847, hF, w050874⟩ := hC
  have hsum : ∑ i, (e' (e.symm i)).natAbs = ∑ l, (e' l).natAbs :=
    e.symm.sum_comp fun l => (e' l).natAbs
  have w683593 : card ι * p ^ m ≤ W * p ^ m := Nat.mul_le_mul_right _ w858299
  rcases hK with ⟨rfl, rfl, rfl⟩ | ⟨⟨l₀, hl₀⟩, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine w154248 e m D _ q w814094 0 0 0 (2 * (W * p ^ m)) 0 0
      (w512847 _ _ _ _ _ q hV hqW) (by simp) ?_
    simp only [Pi.zero_apply, Int.natAbs_zero, Finset.sum_const_zero, mul_zero, add_zero]
    have e1 : (5 * W + D) * p ^ m = 5 * (W * p ^ m) + D * p ^ m := by ring
    omega
  · have hcF : ¬ (p : ℤ) ∣ e' (e.symm (e l₀)) := by simpa using hl₀
    have w826622 := hF _ _ _ _ _ q hV hqW (fun i => e' (e.symm i)) (e l₀) _ hcF (w003287 _ _)
    rw [hsum] at w826622
    generalize hM : min ((l + 10 * card ι + 10 + ∑ l, (e' l).natAbs) * p ^ m) (W * p ^ m) = M at w826622
    have h1 : M ≤ (D + ∑ l, (e' l).natAbs) * p ^ m := by
      rw [← hM]
      exact (min_le_left _ _).trans (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨N₀, hN₀⟩ := Nat.exists_eq_add_of_le (show M + p ^ m * ∑ l, (e' l).natAbs ≤
        (D + 2 * ∑ l, (e' l).natAbs) * p ^ m by
      generalize ∑ l, (e' l).natAbs = S at h1 ⊢
      have e2 : (D + 2 * S) * p ^ m = (D + S) * p ^ m + p ^ m * S := by ring
      omega)
    refine w154248 e m D _ q w814094 e' 0            _ _ _ N₀ w826622 ?_ ?_
    · rw [hN₀]
      ring
    · generalize ∑ l, (e' l).natAbs = S at h1 hN₀ ⊢
      have e1 : (5 * W + D + 3 * S) * p ^ m =
          5 * (W * p ^ m) + (D + S) * p ^ m + 2 * (p ^ m * S) := by
        ring
      have e2 : (D + 2 * S) * p ^ m = (D + S) * p ^ m + p ^ m * S := by ring
      omega
  · refine w154248 e m D _ q w814094 e' 1 _ _ _ 0 (w050874 _ _ _ _ _ q hV hqW _) (by ring) ?_
    generalize ∑ l, (e' l).natAbs = S
    have e1 : (5 * W + D + 3 * S) * p ^ m = 5 * (W * p ^ m) + D * p ^ m + 3 * (p ^ m * S) := by ring
    omega

end w403962.w820376.w057328

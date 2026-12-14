module
public import P.M85616
public import P.M31095

public section

noncomputable section

namespace w439130.w611278.w960669

open w141474 w308576

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : w558219 R K g}

private theorem w404842 {B : Type} [CommRing B] [Algebra B K] (D : Derivation B K K)
    (d : ℤ) : D ((2 : K) ^ d) = 0 := by
  have h : ∀ n : ℕ, D ((2 : K) ^ n) = 0 := fun n => by
    have := D.map_natCast (2 ^ n)
    push_cast at this
    exact this
  rcases d with n | n
  · simpa only [Int.ofNat_eq_coe, zpow_natCast] using h n
  · rw [zpow_negSucc, D.leibniz_inv, h, smul_zero]

private theorem w565717 {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K]
    (π : w689945 F B) (a : Fin g) :
    algebraMap B K (π.v668546 a) ≠ 0 ∧ F.scale (algebraMap B K (π.v668546 a)) =
      2 ^ (if (a : ℕ) = 0 then 0 else F.w463037 + g * F.w719261) *
        algebraMap B K (π.v668546 a) := by
  have hm : algebraMap B K (π.w382116.minor π.base) = algebraMap R K (F.minor π.base) := by
    rw [π.w414413, ← IsScalarTower.algebraMap_apply]
  unfold w689945.v668546 w678951
  split_ifs with ha
  · simp
  · rw [hm]
    refine ⟨fun h0 => ?_, (w571105 R K g F B π).1 π.base⟩
    have := π.w401934.map (algebraMap B K)
    rw [hm, h0] at this
    exact not_isUnit_zero this

private theorem w432236 {B : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (π : w689945 F B) (hg : 0 < g) (hc : F.w719261 = 1) : (2 : K) ≠ 0 := by
  intro h2
  have hm := (w571105 R K g F B π).1 π.base
  rw [h2, zero_pow (by rw [hc]; omega), zero_mul, map_eq_zero] at hm
  have := π.w401934.map (algebraMap B K)
  rw [π.w414413, ← IsScalarTower.algebraMap_apply, hm] at this
  exact not_isUnit_zero this

private theorem w180785 {B T : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (π : w689945 F B) {𝒟 : w857924 F B T}
    (hs : π.w141924 𝒟) {Γ : 𝒟.v700250} (hΓ : w518590 Γ) (hg : 0 < g)
    (hc : F.w719261 = 1) (a : Fin g) {d : ℤ} {v : w208618 B F.coord} (w573381 : v ∈ Γ.degree d) :
    𝒟.w452204 a v ∈ Γ.degree (d + w924379 F a) := by
  rw [hΓ.2] at w573381 ⊢
  have hf := hs.2.2.2.2.2.2 a v
  have w890153 := (w571105 R K g F B π).2 π.base a (v : K)
  rw [w573381, Derivation.leibniz, w404842, smul_zero, add_zero, smul_eq_mul, ← hf, map_mul,
    (w565717 π a).2] at w890153
  have h2 := w432236 π hg hc
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ h2) (w565717 π a).1)
  rw [w890153]
  simp only [← zpow_natCast]
  have w354342 : (2 : K) ^ ((F.w463037 + (g - 1) * F.w719261 : ℕ) : ℤ) * 2 ^ d =
      2 ^ (((if (a : ℕ) = 0 then 0 else F.w463037 + g * F.w719261 : ℕ)) : ℤ) *
        2 ^ (d + w924379 F a) := by
    rw [← zpow_add₀ h2, ← zpow_add₀ h2]
    congr 1
    unfold w924379
    split_ifs <;> push_cast [Nat.cast_sub (show 1 ≤ g from hg)] <;> ring
  linear_combination (algebraMap B K (π.v668546 a) * ((𝒟.w452204 a v : w208618 B F.coord) : K)) * w354342

private theorem w941425 {S V : Type} [CommRing S] [CommRing V] (f : S →+* V) {m : ℕ}
    (u w : Fin m → S) (p : Prop) [Decidable p] (hw : ∑ i, u i * w i = if p then 1 else 0) :
    ∑ i, f (u i) * f (w i) = if p then 1 else 0 := by
  have := congrArg f hw
  rw [map_sum] at this
  simp only [map_mul] at this
  rw [this]
  split_ifs <;> simp

private theorem w986883 {T V : Type} [CommRing T] [CommRing V] [Algebra T V] {n m : ℕ}
    (C : Fin n → T) (y : Fin n → Fin m → V) (x : Fin m → V) (a b : Fin n)
    (hd : ∀ a', ∑ i, x i * y a' i = if a = a' then 1 else 0)
    (hk : ∀ i, y b i = ∑ a', C a' • y a' i) : algebraMap T V (C a) = if a = b then 1 else 0 := by
  have h1 := hd b
  simp only [hk, Finset.mul_sum, mul_smul_comm] at h1
  rw [Finset.sum_comm] at h1
  simp only [← Finset.smul_sum, hd, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at h1
  rw [Algebra.smul_def, mul_one] at h1
  exact h1

variable {k : Type} [Field k] {ρ : F.v760493 k} {h : R}

set_option maxHeartbeats 1000000 in
private theorem w111330 (P : w970956 ρ h (FractionRing ρ.Red)) (Γ : P.v452872.w335355.v700250)
    (hΓ : letI := P.algebra; w518590 (𝒟 := P.w335355) Γ) (hg : 0 < g)
    (hc : F.w719261 = 1) (t : kˣ) (φ : P.v452872.w924271 Γ t) (b a : Fin g) :
    φ.matrix b a * algebraMap k (FractionRing ρ.Red) ((t : k) ^ w924379 F a) =
      if a = b then 1 else 0 := by
  have ht : (t : k) ≠ 0 := t.ne_zero
  have key : ∀ v, P.v452872.w335355.red (P.v452872.w335355.w452204 b v) =
      ∑ a, (φ.matrix b a * algebraMap k (FractionRing ρ.Red) ((t : k) ^ w924379 F a)) •
        P.v452872.w335355.red (P.v452872.w335355.w452204 a v) := by
    intro v
    have w573381 : v ∈ AddSubgroup.closure (⋃ d, Γ.degree d) := by rw [Γ.w526588]; trivial
    induction w573381 using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨d, hx⟩ := Set.mem_iUnion.1 hx
      have e1 := φ.w162249 b (P.v452872.w335355.red x)
      have hfr : ∀ a, P.v452872.w335355.field a (P.v452872.w335355.red x) =
          P.v452872.w335355.red (P.v452872.w335355.w452204 a x) := fun a => P.v452872.w335355.w056959 a x
      rw [φ.w825704 d x hx, Derivation.map_smul] at e1
      erw [hfr] at e1
      have e2 : ∀ a ∈ Finset.univ, φ.matrix b a • φ.onFun (P.v452872.w335355.field a (P.v452872.w335355.red x)) =
          φ.matrix b a • (algebraMap k (FractionRing ρ.Red) ((t : k) ^ (d + w924379 F a)) •
            P.v452872.w335355.red (P.v452872.w335355.w452204 a x)) := fun a _ => by
        rw [hfr, φ.w825704 _ _ (by
          letI := P.algebra
          exact w180785 P.patch P.standard hΓ hg hc a hx)]
      erw [Finset.sum_congr rfl e2] at e1
      have w578294 : algebraMap k (FractionRing ρ.Red) ((t : k) ^ (-d)) *
          algebraMap k (FractionRing ρ.Red) ((t : k) ^ d) = 1 := by
        rw [← map_mul, ← zpow_add₀ ht, neg_add_cancel, zpow_zero, map_one]
      calc _ = algebraMap k (FractionRing ρ.Red) ((t : k) ^ (-d)) •
            (algebraMap k (FractionRing ρ.Red) ((t : k) ^ d) •
              P.v452872.w335355.red (P.v452872.w335355.w452204 b x)) := by
            rw [smul_smul, w578294, one_smul]
        _ = _ := by
            rw [e1, Finset.smul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [smul_smul, smul_smul, zpow_add₀ ht, map_mul]
            congr 1
            linear_combination (φ.matrix b a *
              algebraMap k (FractionRing ρ.Red) ((t : k) ^ w924379 F a)) * w578294
    | zero => simp
    | add x y _ _ hx hy =>
      have ha : ∀ a : Fin g, P.v452872.w335355.red (P.v452872.w335355.w452204 a (x + y)) =
          P.v452872.w335355.red (P.v452872.w335355.w452204 a x) + P.v452872.w335355.red (P.v452872.w335355.w452204 a y) :=
        fun a => by
          rw [Derivation.map_add]
          exact P.v452872.w335355.red.map_add _ _
      simp only [ha]
      rw [hx, hy, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [← smul_add]; exact congrArg _ (ha a).symm
    | neg x _ hx =>
      rw [Derivation.map_neg, P.v452872.w335355.red.map_neg, hx, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by
        rw [← smul_neg]
        exact congrArg _ (by rw [Derivation.map_neg]; exact (P.v452872.w335355.red.map_neg _).symm)
  obtain ⟨m, u, w, -, hw⟩ := P.v452872.w335355.dual P.v452872.w335355.origin a
  have w418967 : ∀ a' : Fin g, ∑ i, P.v452872.w335355.red (u i) * P.v452872.w335355.red (P.v452872.w335355.w452204 a' (w i)) =
      if a = a' then 1 else 0 := fun a' =>
    w941425 P.v452872.w335355.red u _ _ (hw a')
  apply P.v452872.w335355.injective
  refine (w986883 (fun a' => φ.matrix b a' *
    algebraMap k (FractionRing ρ.Red) ((t : k) ^ w924379 F a'))
    (fun a' i => P.v452872.w335355.red (P.v452872.w335355.w452204 a' (w i))) (fun i => P.v452872.w335355.red (u i))
    a b w418967 fun i => key (w i)).trans ?_
  by_cases hab : a = b
  · rw [if_pos hab]
    exact (if_pos hab).trans (algebraMap (FractionRing ρ.Red) P.v452872.Total).map_one.symm
  · rw [if_neg hab]
    exact (if_neg hab).trans (algebraMap (FractionRing ρ.Red) P.v452872.Total).map_zero.symm

private theorem w790480 (P : w970956 ρ h (FractionRing ρ.Red))
    {Γ : P.v452872.w335355.v700250} {t : kˣ} (φ : P.v452872.w924271 Γ t) {n : ℕ} {r : R}
    (hr : F.scale (algebraMap R K r) = 2 ^ n * algebraMap R K r) :
    φ.w830426 (P.v452872.w335355.base (algebraMap R (v108557 K h) r)) =
      algebraMap k (FractionRing ρ.Red) ((t : k) ^ n) * P.v452872.w335355.base (algebraMap R (v108557 K h) r) := by
  letI := P.algebra
  have hb : P.v452872.w335355.base (algebraMap R (v108557 K h) r) =
      algebraMap ρ.Red (FractionRing ρ.Red) (ρ.red r) := by
    change P.w335355.base _ = _
    rw [P.standard.1]
    exact P.algebraMap_eq r
  rw [hb]
  have w734129 := φ.w640002 (ρ.red r)
  rw [φ.w375310 n _ (ρ.w851562 n r hr)] at w734129
  first
  | rw [Algebra.smul_def, map_mul, AlgHom.commutes] at w734129
  | erw [AlgHom.map_smul_of_tower, Algebra.smul_def] at w734129
  | erw [map_smul, Algebra.smul_def] at w734129
  exact w734129

private theorem w739507 {E : Type} (ι : E → F.w400530)
    (P : w970956 ρ h (FractionRing ρ.Red)) {Γ : P.v452872.w335355.v700250} {t : kˣ}
    (φ : P.v452872.w924271 Γ t) (e : E) (a : Fin g) :
    φ.w830426 (P.v452872.w335355.base (w476194 P.patch ι e a)) =
      algebraMap k (FractionRing ρ.Red)
        ((t : k) ^ (if (a : ℕ) = 0 then F.w463037 + g * F.w719261 else 0)) *
        P.v452872.w335355.base (w476194 P.patch ι e a) := by
  have hM := w790480 P φ
    ((w571105 R K g F (v108557 K h) P.patch).1 (Function.update P.patch.base a (ι e)))
  unfold w476194 w689945.v668546 w678951
  split_ifs with ha
  · rw [Ring.inverse_one, mul_one]
    exact hM
  · have hu := P.patch.w401934
    rw [P.patch.w414413] at hu ⊢
    have hW := w790480 P φ ((w571105 R K g F (v108557 K h) P.patch).1 P.patch.base)
    have hXY : P.v452872.w335355.base (Ring.inverse (algebraMap R (v108557 K h) (F.minor P.patch.base))) *
        P.v452872.w335355.base (algebraMap R (v108557 K h) (F.minor P.patch.base)) = 1 := by
      rw [← RingHom.map_mul, Ring.inverse_mul_cancel _ hu, RingHom.map_one]
    have hst : algebraMap k (FractionRing ρ.Red) ((t : k) ^ (F.w463037 + g * F.w719261)) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap k (FractionRing ρ.Red)).injective]
      exact pow_ne_zero _ t.ne_zero
    have hY : P.v452872.w335355.base (algebraMap R (v108557 K h) (F.minor P.patch.base)) ≠ 0 :=
      right_ne_zero_of_mul_eq_one hXY
    have w375411 := congrArg φ.w830426 hXY
    rw [RingHom.map_mul, RingHom.map_one, hW] at w375411
    rw [RingHom.map_mul, RingHom.map_mul, hM, eq_inv_of_mul_eq_one_left w375411, eq_inv_of_mul_eq_one_left hXY,
      pow_zero, RingHom.map_one, one_mul]
    field_simp

public theorem w856976 : w701662 := by
  intro R K E _ _ _ g F ι k _ ρ h P Γ hΓ hc t φ e
  refine funext fun (i : Fin g) => ?_
  have hg : 0 < g := i.pos
  have hinv : ∀ a : Fin g, φ.matrix i a = (if a = i then 1 else 0) *
      algebraMap k (FractionRing ρ.Red) ((t : k) ^ (-w924379 F a)) := fun a => by
    rw [← w111330 P Γ hΓ hg hc t φ i a, mul_assoc, ← RingHom.map_mul, ← zpow_add₀ t.ne_zero,
      add_neg_cancel, zpow_zero, RingHom.map_one, mul_one]
  have hex : -w924379 F i +
      (((if (i : ℕ) = 0 then F.w463037 + g * F.w719261 else 0 : ℕ)) : ℤ) = 1 := by
    unfold w924379
    rw [hc]
    split_ifs <;> push_cast <;> ring
  show ∑ a : Fin g, φ.matrix i a * φ.w830426 (P.v452872.w335355.base (w476194 P.patch ι e a)) = _
  rw [Finset.sum_eq_single i (fun a _ ha => by rw [hinv a, if_neg ha, zero_mul, zero_mul])
    (fun hi => absurd (Finset.mem_univ i) hi)]
  rw [hinv i, if_pos rfl, one_mul, w739507 ι P φ e i, ← mul_assoc, ← RingHom.map_mul,
    ← zpow_natCast, ← zpow_add₀ t.ne_zero, hex, zpow_one, Algebra.smul_def]

end w439130.w611278.w960669

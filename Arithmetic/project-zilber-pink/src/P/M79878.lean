import P.M28939
import P.M89640
import P.M43507
import P.M79576
import P.M64573
set_option autoImplicit false
noncomputable section
section
namespace w228282.w642562
open Matrix Complex w810138
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem w774020 (l : w326116) {𝔲 : Sub r} {c : ℕ} (s : w117227 (v482476 g 𝔲) c) : ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, w155687 A) → w117227 𝔩 N → w117227 (v482476 g 𝔲 ⊔ 𝔩) (N + c) := by
  have fix : ∀ γ : w467740 (g + r), w419489 γ → ∀ A ∈ v482476 g 𝔲, v886128 γ.1 * A * v886128 γ⁻¹.1 = A := fun γ hγ A hA => by
    obtain ⟨S, -, rfl⟩ := ((l.w057649 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, ha, b, c, -, e⟩ := (((l.w051665 g r).1 ℚ).1 _).1 ((l.w051665 g r).2.2.1 γ hγ).1
    have := (((l.w051665 g r).1 ℚ).2.2 a ha b c).2.2 0 0 0 S (by simp [w238469])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← w231131, mul_inv_cancel, show v886128 (1 : w467740 (g + r)).1 = 1 from
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
    simp [w601501]
  obtain ⟨γ₀, h0, hc⟩ := s
  refine fun 𝔩 N hp ⟨γ, h1, hN⟩ => ⟨γ, h1, ?_⟩
  have w962180 := w798941 l 𝔲 hp
  let 𝔰 : Lie (g + r) :=
    { toSubmodule := (v482476 g 𝔲).toSubmodule ⊔ 𝔩.toSubmodule
      lie_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
        refine Submodule.mem_sup.2 ⟨⁅a, a'⁆ + ⁅a, b'⁆ + ⁅b, a'⁆, add_mem (add_mem ((v482476 g 𝔲).lie_mem ha ha')
          ((LieSubalgebra.mem_normalizer_iff' _ _).1 (w962180 hb') a ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (w962180 hb) a' ha'),
          ⁅b, b'⁆, 𝔩.lie_mem hb hb', ?_⟩
        rw [add_lie, lie_add, lie_add]; abel }
  have le : v482476 g 𝔲 ⊔ 𝔩 ≤ 𝔰 := sup_le (fun _ x => Submodule.mem_sup_left x) fun _ x => Submodule.mem_sup_right x
  refine le_trans (b := 𝔰.toSubmodule) le (sup_le (hc.trans (Submodule.span_mono ?_)) (hN.trans (Submodule.span_mono ?_)))
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_left (b := 𝔩) a, B, fun i j => (b i j).trans (by push_cast; omega), by rw [e, fix _ h0 A a, fix _ h1 A a]⟩
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_right (a := v482476 g 𝔲) a, B, fun i j => (b i j).trans (by push_cast; omega), e⟩
end w228282.w642562
end
namespace w056784.L
open Matrix Complex w810138 w228282 w228282.w580425
open w228282.w642562 (w870640 ht w022064 w703009 w536022 v019152 w902915 w693447 w892880)
variable {g r : ℕ}

theorem w526563 {κ : Type} [Fintype κ] [DecidableEq κ] {n N B q₀ e : ℕ} (w811750 : ∀ (ι : Type) (A : ι → Fin n → ℤ) (b : ι → ℤ),
    (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) → (∃ x : Fin n → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : Fin n → ℤ),
      0 < q ∧ q ≤ B ∧ (∀ k, |z k| ≤ B) ∧ ∀ i, ∑ k, A i k * z k = q * b i) (w966260 : 1 ≤ N) {a : Fin n → κ → ℕ}
    (ha : ∀ i k, a i k ≤ N) {u : κ → ℂ} {k : κ} (u0 : u k ≠ 0) {w930615 : ℂ} (t0 : w930615 ≠ 0) (q0 : 0 < q₀) {γ : κ → ℕ}
    (hγ : ∀ k', u k' = 0 → γ k' = 0) {j j' : Fin e → Fin n} (hj : ∀ k', u k' ≠ 1 →
      ∑ l, a (j l) k' = (if k' = k then q₀ else 0) + γ k' ∧ ∑ l, a (j' l) k' = γ k') :
    ∃ (q : ℕ) (z : Fin n → ℤ), 0 < q ∧ q ≤ B ∧ (∀ i, (z i).natAbs ≤ B) ∧
      u k ^ (q : ℤ) = ∏ i, ((∏ k', u k' ^ a i k') / w930615) ^ z i := by
  classical
  have w087246 : (q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
  have w632491 : (1 : ℤ) ≤ N := by exact_mod_cast w966260
  have ne : ∀ j : Fin e → Fin n, (∀ k', u k' = 0 → ∑ l, a (j l) k' = 0) → ∀ l, ∏ k', u k' ^ a (j l) k' ≠ 0 := fun j h l =>
    Finset.prod_ne_zero_iff.2 fun k' _ z => (pow_eq_zero_iff'.1 z).2
      (Finset.sum_eq_zero_iff.1 (h k' (pow_eq_zero_iff'.1 z).1) l (Finset.mem_univ l))
  have n1 := ne j fun k' z => by
    rw [(hj k' (z ▸ zero_ne_one)).1, hγ k' z, if_neg fun x : k' = k => u0 (x ▸ z)]
  have w570428 := ne j' fun k' z => by rw [(hj k' (z ▸ zero_ne_one)).2, hγ k' z]
  have w361913 : ∀ f : Fin n → ℝ, ∑ i, f i * ((∑ l, ((if j l = i then (1 : ℝ) else 0) - if j' l = i then 1 else 0)) / q₀) =
      (∑ l, f (j l) - ∑ l, f (j' l)) / q₀ := fun f => by
    simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [mul_sub]
  obtain ⟨q, z, a1, a2, a3, w560602⟩ := w811750 (Fin n ⊕ Option κ)
    (Sum.elim (fun i i' => if i' = i ∧ ∏ k', u k' ^ a i k' = 0 then 1 else 0)
      fun o i => o.elim 1 fun k' => if u k' = 1 then 0 else a i k')
    (Sum.elim 0 fun o => o.elim 0 fun k' => if u k' ≠ 1 ∧ k' = k then 1 else 0) (by
      rintro (i | _ | k')
      · exact ⟨by simp, fun i' => by simp only [Sum.elim_inl]; split_ifs <;> simp [w966260]⟩
      · exact ⟨by simp, fun i' => by simp [w966260]⟩
      · exact ⟨by simp only [Sum.elim_inr, Option.elim]; split_ifs <;> simp [w966260],
          fun i' => by simp only [Sum.elim_inr, Option.elim]; split_ifs <;> simp [ha]⟩) ⟨_, fun x => (w361913 _).trans (by
      rcases x with i | _ | k'
      · have m1 : ∀ l, ¬ (j l = i ∧ ∏ k', u k' ^ a i k' = 0) := fun l y => n1 l (y.1 ▸ y.2)
        have w066881 : ∀ l, ¬ (j' l = i ∧ ∏ k', u k' ^ a i k' = 0) := fun l y => w570428 l (y.1 ▸ y.2)
        simp [m1, w066881]
      · simp
      · by_cases y : u k' = 1
        · simp [y]
        · simp only [Sum.elim_inr, Option.elim, if_neg y, Int.cast_natCast, ← Nat.cast_sum, (hj k' y).1, (hj k' y).2]
          by_cases w : k' = k
          · simp [w, w087246, w ▸ y]
          · simp [w])⟩
  clear w811750 w361913 ne n1 w570428 hj hγ
  refine ⟨q, z, a1, a2, fun i => by have := abs_le.1 (a3 i); omega, ?_⟩
  have z0 : ∀ i, ∏ k', u k' ^ a i k' = 0 → z i = 0 := fun i y => by simpa [y] using w560602 (.inl i)
  have w617143 : ∑ i, z i = 0 := by simpa using w560602 (.inr none)
  simp only [div_zpow, Finset.prod_div_distrib, w274158 t0, w617143, zpow_zero, div_one, ← Finset.prod_zpow, ← zpow_natCast,
    ← _root_.zpow_mul]
  rw [Finset.prod_comm, ← Finset.prod_ite_eq_of_mem' Finset.univ k (fun _ => u k ^ (q : ℤ)) (Finset.mem_univ k)]
  refine Finset.prod_congr rfl fun k' _ => ?_
  by_cases y : u k' = 1
  · split_ifs with w
    · rw [← w, y]; simp
    · simp [y]
  by_cases w253539 : u k' = 0
  · rw [if_neg fun x : k' = k => u0 (x ▸ w253539)]
    refine (Finset.prod_eq_one fun i _ => ?_).symm
    rcases Nat.eq_zero_or_pos (a i k') with v | v
    · simp [v]
    · rw [z0 i (Finset.prod_eq_zero (Finset.mem_univ k') (by rw [w253539, zero_pow v.ne'])), mul_zero, zpow_zero]
  have := w560602 (.inr (some k'))
  simp only [Sum.elim_inr, Option.elim, ne_eq, y, if_false, not_false_eq_true, true_and] at this
  rw [w274158 w253539, this]
  split_ifs with w
  · rw [w, mul_one]
  · simp

theorem w069386 {M : ℕ} {𝔲 : w228282.Sub r} {s : Finset (w892880 r)} (hs : Function.Bijective fun (S : 𝔲) (m : s) => w693447 S.1 m.1)
    (c : w570889 r → w529675 g M) (k : w247873 g r M) : ∃ (q₀ : ℕ) (β β' : w247873 g r M →₀ ℕ), 0 < q₀ ∧ w843587 𝔲 β β' ∧ ∀ k', k' ≠ (none, c none) →
      (∀ m ∈ s, k' ≠ (some m, c (some m))) → β k' = (if k' = k then q₀ else 0) ∧ β' k' = 0 := by
  choose e he using fun m : s => hs.2 (Pi.single m 1)
  obtain ⟨q, q0, n, hn⟩ := w352326 (of fun (m : s) (_ : Unit) => v821038 k.1 ⬝ᵥ (e m).1 *ᵥ v821038 k.1)
  have sp : ∀ m, ((n m ()).toNat : ℚ) = (-n m ()).toNat + q * (v821038 k.1 ⬝ᵥ (e m).1 *ᵥ v821038 k.1) := fun m => by
    have a : ((n m () : ℤ) : ℚ) = q * (v821038 k.1 ⬝ᵥ (e m).1 *ᵥ v821038 k.1) := congrFun (congrFun hn m) ()
    rw [← a]
    exact_mod_cast (by omega : ((n m ()).toNat : ℤ) = (-n m ()).toNat + n m ())
  refine ⟨q, .single k q + ∑ m : s, .single (some m.1, c (some m.1)) (-n m ()).toNat +
    .single (none, c none) (∑ m : s, (n m ()).toNat), ∑ m : s, .single (some m.1, c (some m.1)) (n m ()).toNat +
    .single (none, c none) (q + ∑ m : s, (-n m ()).toNat), q0, ⟨?_, fun S hS => ?_⟩, fun k' x y => ?_⟩
  · simp only [map_add, map_sum, Finsupp.degree_single]; ring
  · let φ : (w247873 g r M →₀ ℕ) →+ ℚ := Finsupp.liftAddHom fun k =>
      (AddMonoidHom.mulRight (v821038 k.1 ⬝ᵥ S *ᵥ v821038 k.1)).comp (Nat.castAddMonoidHom ℚ)
    have p : ∀ k a, φ (.single k a) = a * (v821038 k.1 ⬝ᵥ S *ᵥ v821038 k.1) := fun k a => Finsupp.liftAddHom_apply_single ..
    have lin : ∀ v : Fin r → ℚ, v ⬝ᵥ (∑ m : s, w693447 S m.1 • e m).1 *ᵥ v = ∑ m : s, w693447 S m.1 * (v ⬝ᵥ (e m).1 *ᵥ v) :=
      fun v => by simp [sum_mulVec, dotProduct_sum, smul_mulVec]
    have w221971 : (⟨S, hS⟩ : 𝔲) = ∑ m : s, w693447 S m.1 • e m := hs.1 (funext fun m => ((lin _).trans
      ((Finset.sum_congr rfl fun a _ => congrArg (w693447 S a.1 * ·) (congrFun (he a) m)).trans (by simp [Pi.single_apply]))).symm)
    rw [← w221971] at lin
    change φ _ = φ _
    simp only [map_add, map_sum, p, sp, add_mul, Finset.sum_add_distrib, show (v821038 none : Fin r → ℚ) = 0 from rfl,
      zero_dotProduct, mul_zero, add_zero]
    rw [lin (v821038 k.1), add_comm, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun m _ => (congrArg _ (mul_comm _ _)).trans (mul_assoc _ _ _).symm)
  · have y' : ∀ m : s, k' ≠ (some m.1, c (some m.1)) := fun m => y m.1 m.2
    simp only [Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.single_eq_of_ne x, Finsupp.single_eq_of_ne (y' _),
      Finset.sum_const_zero, add_zero, and_true]
    simp [Finsupp.single_apply, eq_comm]

theorem w596772 (k : w870640) [FiniteDimensional ℚ k] {ι : Type} [Fintype ι] {x : ι → ℂ} {B : ℕ}
    (h : ∀ i, ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ x i ^ (q : ℤ) ∈ k) : ∃ K : w870640, FiniteDimensional ℚ K ∧ k ≤ K ∧
      Module.finrank ℚ K ≤ Module.finrank ℚ k * B ^ Fintype.card ι ∧ ∀ i, x i ∈ K := by
  classical
  choose q q0 w875734 m using h
  choose S c w542968 using fun i => v852754 (Int.natCast_ne_zero.2 (q0 i).ne') (x i ^ (q i : ℤ))
  obtain ⟨K, a, b, d, e⟩ := v414535 k ι x (Fintype.piFinset S) fun σ hσ =>
    Fintype.mem_piFinset.2 fun i => w542968 i _ (by rw [← map_zpow₀, hσ _ (m i)])
  refine ⟨K, a, b, d.trans (Nat.mul_le_mul_left _ ?_), e⟩
  rw [Fintype.card_piFinset]
  exact Finset.prod_le_pow_card _ _ _ fun i _ => (c i).trans (w875734 i)
theorem w774128 (h0 : v019152) (k : w870640) [NumberField k] {ι : Type} (s : Finset ι) {x : ι → ℂ} (h : ∀ i, x i ∈ k) :
    v246913 (∏ i ∈ s, x i) ≤ ∑ i ∈ s, v246913 (x i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using (w912336 h0 k (one_mem k) 0).le
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (w713040 h0 k (h a) (prod_mem fun i _ => h i)).trans (add_le_add_right ih _)

theorem w593147 (G : w486896) (l : w326116) (b : w920562) (X : w205746.Ext) (h0 : v019152) (w656176 : w638137)
    (lc : ∀ g M, v080436 7 g M → ∀ r R, w863139 g r M R → ∀ (T : w300491 (g + r)) (k : w870640) [NumberField k] y, w703009 M T k y →
      ∃ N : ℕ, w117227 (w902915 ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ w299695.E 40 R) : w517395 := by
  classical
  intro g M lv r 𝔲 D R ⟨w785716, hn, hα, sp⟩
  have hM : M ≤ R := (w299695.w633640 95 M).trans w785716.1
  have hR : w299695.w524132 R := le_trans (Nat.le_add_left _ g) ((w299695.w633640 7 _).trans ((Nat.self_le_factorial _).trans
    ((Nat.le_of_dvd lv.1 lv.2).trans hM)))
  have hg : g ≤ R := (Nat.le_add_right g r).trans w785716.2
  have hr : r ≤ R := (Nat.le_add_left r g).trans w785716.2
  have w588463 : 1 ≤ R := le_trans (by norm_num) hR
  obtain ⟨_, w384715⟩ := w642562.w141235 G l b
    (w656176 g M ⟨lv.1, (Nat.factorial_dvd_factorial (w299695.w848451 (by norm_num) _)).trans lv.2⟩).good D
  obtain ⟨e, be, w811750⟩ := w556393.w653873 (Fin D.n) R hR (by rwa [Fintype.card_fin])
  replace lc := lc g M lv r R w785716
  have w595790 := le_refl R
  have w208379 := le_refl (w299695.E 40 R)
  obtain ⟨B, eB⟩ : ∃ B, (R + 2) ^ e = B := ⟨_, rfl⟩
  obtain ⟨C, w164545⟩ : ∃ C, (B + 8 * M ^ 2) ^ Fintype.card (Option (w247873 g r M)) +
    Fintype.card (w247873 g r M × w247873 g r M) * (2 * (D.n * B)) + 1 = C := ⟨_, rfl⟩
  obtain ⟨c, w910061, hc⟩ := ((((w868128.const C).mul w868128.v011996).pow (w299695.E 40 R)).add (w868128.const R)).v651521 (c' := w299695.E 45 R) (by
    rw [← w164545, ← eB]; exact (w299695.v791119 (k := 44) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092))))
  have M0 := lv.1
  generalize w299695.E 40 R = c₁ at lc hc
  generalize w299695.E 45 R = c₂ at w910061
  clear w208379 be hR w785716 lv
  rintro p pm d t ⟨k, _, y, hd, hy, hh⟩
  obtain ⟨T, w534253, ⟨s, cc, hs, x0, x1⟩, -⟩ := w384715 p pm
  clear w384715
  obtain ⟨i₀, n₀⟩ := Function.ne_iff.1 (D.model.ne T w534253.1)
  have t0 := (w552000 y).trans hh
  obtain ⟨u, hu⟩ : ∃ u : w247873 g r M → ℂ, ∀ k, w228282.co M T k = w228282.co M T (none, cc none) * u k :=
    ⟨_, fun k => (mul_div_cancel₀ _ x0).symm⟩
  have u1 : ∀ k, w228282.co M T k = w228282.co M T (none, cc none) → u k = 1 := fun k w =>
    mul_left_cancel₀ x0 ((hu k).symm.trans (w.trans (mul_one _).symm))
  have w456816 : ∀ i, w228282.v454453 D.α (w228282.co M T) i = w228282.co M T (none, cc none) ^ (D.α i₀).degree * ∏ k', u k' ^ D.α i k' := fun i => by
    rw [w228282.v454453, Finsupp.prod_fintype _ _ fun _ => pow_zero _, (D.hom i₀ i).1, Finsupp.degree_eq_sum,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k' _ => by rw [← mul_pow, ← hu]
  have ry : ∀ i, (∏ k', u k' ^ D.α i k') / ∏ k', u k' ^ D.α i₀ k' = y (i, i₀) := fun i => by
    rw [hy, v974137.θ, ← w580425.w175206 ((D.sep p pm T w534253.1).2 ⟨1, one_mem _, T, w534253, (w228282.v834731 T).symm⟩), w022064, w456816, w456816,
      mul_div_mul_left _ _ (pow_ne_zero _ x0)]
  have key : ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ u j ^ (q : ℤ) ∈ k ∧ v246913 (u j ^ (q : ℤ)) ≤ D.n * B * t := fun j => by
    by_cases z : u j = 0
    · refine ⟨1, one_pos, eB ▸ Nat.one_le_pow _ _ (by omega), by simp [z], ?_⟩
      have := w554253 h0 k 0
      simp only [ZeroMemClass.coe_zero, Height.logHeight₁_zero, zero_div] at this
      rw [z, Nat.cast_one, zpow_one, this]
      positivity
    obtain ⟨q₀, β, β', q0, w265582, hβ⟩ := w069386 hs cc j
    obtain ⟨γ, f, w586492, hf⟩ := D.gen T w534253.1 {β, β'} (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨⟨rfl, fun _ _ => rfl⟩, w265582⟩, ⟨w265582.1.symm, fun S x => (w265582.2 S x).symm⟩, rfl, fun _ _ => rfl⟩)
    obtain ⟨j₁, e₁⟩ := hf β (Finset.mem_insert_self _ _)
    obtain ⟨j₂, e₂⟩ := hf β' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨q, w, a1, a2, a3, w560602⟩ := w526563 (B := B) (fun ι A a x => by rw [← eB]; exact_mod_cast (w811750 ι R A a x).2) w588463
      (a := fun i k => D.α i k) (fun i k => (Finsupp.le_degree k _).trans (hα i)) z (right_ne_zero_of_mul (w456816 i₀ ▸ n₀)) q0
      (γ := γ) (fun k' x => by_contra fun v => w586492 k' (Finsupp.mem_support_iff.2 v) (by rw [hu, x, mul_zero]))
      (j := j₁) (j' := j₂) fun k' x => by
        obtain ⟨v₁, v₂⟩ := hβ k' (fun v => x (u1 _ (v ▸ rfl))) fun m hm v => x (u1 _ (v ▸ x1 m hm))
        rw [← Finsupp.finset_sum_apply, ← Finsupp.finset_sum_apply, ← e₁, ← e₂, Finsupp.add_apply, Finsupp.add_apply, v₁, v₂,
          zero_add]
        exact ⟨rfl, rfl⟩
    simp only [ry] at w560602
    refine ⟨q, a1, a2, w560602 ▸ prod_mem fun i _ => zpow_mem (y _).2 _, ?_⟩
    rw [w560602]
    refine (w774128 h0 k _ fun i => zpow_mem (y _).2 _).trans ((Finset.sum_le_card_nsmul _ _ (B * t) fun i _ => ?_).trans
      (by simp [mul_assoc]))
    rw [w912336 h0 k (y _).2]
    exact mul_le_mul (Nat.cast_le.2 (a3 i)) ((w929707 h0 y _).trans hh) (w436419 h0 k (y _).2) (Nat.cast_nonneg B)
  obtain ⟨K, _, le, w635076, w217705⟩ := w596772 k (x := fun o : Option (w247873 g r M) => o.elim (w642562.w882505 M) u) (B := B + 8 * M ^ 2) (by
    rintro (_ | j)
    · exact ⟨8 * M ^ 2, by positivity, Nat.le_add_left _ _, by
        rw [zpow_natCast]; exact (w527224.w456837.w064272 M0).1.symm ▸ one_mem k⟩
    · exact (key j).imp fun q x => ⟨x.1, x.2.1.trans (Nat.le_add_right _ _), x.2.2.1⟩)
  have := w086941 K
  have hU : ∀ j, v246913 (u j) ≤ D.n * B * t := fun j => (key j).elim fun q x =>
    (w938261 h0 K (w217705 (some j)) (Int.natCast_ne_zero.2 x.1.ne')).trans x.2.2.2
  obtain ⟨N, sz, hN⟩ := lc T K (fun i => ⟨u i.1 * u i.2 ^ (-1 : ℤ), mul_mem (w217705 (some _)) (zpow_mem (w217705 (some _)) _)⟩)
    ⟨w534253.1, w217705 none, fun i => by rw [w022064, hu i.1, hu i.2, mul_div_mul_left _ _ x0, div_eq_mul_inv, ← _root_.zpow_neg_one]⟩
  refine ⟨N + R, ?_, w642562.w845540 l D pm w534253 (w642562.w774020 l (w826661 ((w202625 X D.symm).2 R sp)) _ N
    (w642562.w519241 l w642562.w643279 w534253.1).1.2.1 sz)⟩
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [Nat.cast_add]
  refine le_trans (add_le_add_left (hN.trans (pow_le_pow_left₀ (add_nonneg (add_nonneg (Nat.cast_nonneg _) (w552000 _))
    zero_le_two) ?_ _)) _) ((hc (d + t + 2) (by linarith)).2.trans (pow_le_pow_right₀ (by linarith) w910061))
  have a1 : (Module.finrank ℚ K : ℝ) ≤ d * C := by
    exact_mod_cast w635076.trans (Nat.mul_le_mul hd (by omega))
  have a2 : (1 : ℝ) ≤ C := Nat.one_le_cast.2 (by omega)
  have a3 : (Fintype.card (w247873 g r M × w247873 g r M) : ℝ) * (2 * (D.n * B)) ≤ C := by exact_mod_cast (by omega)
  have w560602 := Finset.sum_le_card_nsmul Finset.univ (fun i : w247873 g r M × w247873 g r M => v246913 (u i.1 * u i.2 ^ (-1 : ℤ)))
    (2 * (D.n * B) * t) fun i _ => (w713040 h0 K (x := u i.1) (y := u i.2 ^ (-1 : ℤ)) (w217705 (some _))
      (zpow_mem (w217705 (some _)) _)).trans (by
      have := w912336 h0 K (x := u i.2) (w217705 (some _)) (-1)
      simp only [Int.natAbs_neg, Int.natAbs_one, Nat.cast_one, one_mul] at this
      linarith [hU i.1, hU i.2])
  rw [nsmul_eq_mul, Finset.card_univ, ← mul_assoc] at w560602
  rw [w711638 h0]
  have w531508 := w560602.trans (mul_le_mul_of_nonneg_right a3 t0)
  clear * - a1 a2 w531508
  change _ + ∑ i : w247873 g r M × w247873 g r M, v246913 (u i.1 * u i.2 ^ (-1 : ℤ)) + 2 ≤ C * (d + t + 2)
  linarith
end w056784.L

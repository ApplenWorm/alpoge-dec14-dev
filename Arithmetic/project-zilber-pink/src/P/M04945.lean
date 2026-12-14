import P.M71731
import P.M32024
import P.M95820
import P.M39966
import P.M45247

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.w975152.K
open Matrix Polynomial w581521.L
open Lie (w059037 v298013)
open NormedSpace (exp)
open w245920 (w704041 w704268 v729306 ev)
open w851932 (v050344 One)
open w581521.w234091 (w917721 w125699 w587449 w608540 w825642)
variable {n p : ℕ} [f : Fact p.Prime]

theorem w567495 : w400799 := fun n p _ j a h => by
  choose A hA using h
  obtain rfl : a = 1 + (2 * p : ℤ_[p]) • of A := Matrix.ext fun i i' => eq_add_of_sub_eq' (hA i i')
  exact w221963 (j.comp PadicInt.Coe.ringHom) (j.injective.comp Subtype.val_injective) _
theorem v833398 : w856818 := fun n p _ j 𝒮 Q h => by
  letI := j.toAlgebra
  obtain ⟨τ, β, s, F, i, rfl⟩ := v989340 ℚ_[p] Q
  have e : ∀ a, w382967 (∑ b ∈ s, β b • (F b).map (algebraMap ℚ_[p] ℂ)) (v950947 j a) = ∑ b ∈ s, ev (.id _) (F b) (v729306 a) • β b := fun a =>
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun b _ => (MvPolynomial.smul_eval _ _ _).trans ((mul_comm _ _).trans
      (congrArg (· * _) ((MvPolynomial.eval_map _ _ _).trans (MvPolynomial.eval₂_comp_left j (.id _) _ _).symm))))
  replace h := fun a m => linearIndependent_iff'.1 i s _ ((e a).symm.trans (h a m))
  refine ⟨fun a k => (e a).trans (Finset.sum_eq_zero fun b m => smul_eq_zero_of_left ?_ _), fun Θ k t => (map_sum _ _ _).trans
    (Finset.sum_eq_zero fun b m => (MvPolynomial.smul_eval _ _ _).trans (mul_eq_zero_of_right _ (w368298 _ Θ (fun N =>
      by rw [MvPolynomial.eval₂_map]; exact k _ (fun a l => h a l b m) N) t)))⟩
  choose c c1 c2 using k
  exact tendsto_nhds_unique (w737769 (F b) a c c2) (tendsto_const_nhds.congr fun l => (h _ (c1 l) b m).symm)
theorem w293358 (w541791 : w810138.w250134.w745613) : w751762 := fun n Φ 𝔞 c h k => by
  obtain ⟨ψ, e⟩ := w541791 _ _ ℂ ((Ideal.Quotient.mk 𝔞).comp (MvPolynomial.aeval (R := ℂ) Φ).toRingHom) (MvPolynomial.eval c)
    ((w513737 Φ fun j => ⟨_, h j⟩).trans _ _ (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective))
    fun F m => k F (Ideal.Quotient.eq_zero_iff_mem.1 m)
  have : MvPolynomial.eval (fun i => ψ (Ideal.Quotient.mk 𝔞 (.X i))) = ψ.comp (Ideal.Quotient.mk 𝔞) := MvPolynomial.ringHom_ext
    (fun a => by simpa using (DFunLike.congr_fun e (.C a)).symm) (by simp)
  exact ⟨_, fun g m => by rw [this, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 m, map_zero],
    fun s => by simpa [this] using DFunLike.congr_fun e (.X s)⟩

abbrev w954871 (p : ℕ) [Fact p.Prime] : w427199 n ℤ →+* w427199 n ℤ_[p] := (Int.castRingHom _).mapMatrix
abbrev w457948 (m : ℕ) : w427199 n ℤ_[p] →+* w427199 n (ZMod (p ^ m)) := (PadicInt.toZModPow m).mapMatrix
abbrev w744206 (N : ℕ) : w427199 n ℤ →+* w427199 n (ZMod N) := (Int.castRingHom _).mapMatrix
theorem w957279 {m : ℕ} {a b : w427199 n ℤ_[p]} : (∀ i i', (p : ℤ_[p]) ^ m ∣ a i i' - b i i') ↔ w457948 m a = w457948 m b :=
  (forall₂_congr fun _ _ => by rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff]; rfl).trans
    Matrix.ext_iff
theorem w885975 (m : ℕ) (A : w427199 n ℤ) : w457948 m (w954871 p A) = w744206 _ A := Matrix.ext fun _ _ => map_intCast (PadicInt.toZModPow m) _
theorem w260972 {m : ℕ} {a : w427199 n ℤ_[p]} {A : w427199 n ℤ} : (∀ i i', (p : ℤ_[p]) ^ m ∣ a i i' - A i i') ↔ w457948 m a = w744206 _ A :=
  (w957279 (b := w954871 p A)).trans (by rw [w885975])
theorem w917942 {a b : w427199 n ℤ_[p]} (h : ∀ m, w457948 m a = w457948 m b) : a = b :=
  Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun m => congrFun₂ (h m) i j
theorem w831555 (u : ℕ → w427199 n ℤ) (h : ∀ m, w217210 (p ^ m) (u m) (u (m + 1))) : ∃ a : w427199 n ℤ_[p], ∀ m, w457948 m a = w744206 _ (u m) :=
  (w015122 u fun m i i' => by exact_mod_cast w125699 (h m) i i').imp fun _ k m => w260972.1 (k m)
theorem w714172 {L : w148367 n} {a : w427199 n ℤ_[p]} {u : ℕ → w427199 n ℤ} (h : ∀ m, w457948 m a = w744206 _ (u m)) {v} (i : w217210 (p ^ 1) (v * u 1) 1)
    (k : ∀ m x, w217210 (p ^ m) (u m * ad L ℤ x) (ad L ℤ (u m *ᵥ x) * u m)) : v298013 L a := by
  refine ⟨(isUnit_iff_isUnit_det a).2 (by_contra fun z => ?_), fun x => w917942 fun m => ?_⟩
  · have : Fact (1 < p ^ 1) := ⟨(pow_one p).symm ▸ f.1.one_lt⟩
    have e := congrArg det ((map_mul (w744206 _) _ _).symm.trans ((w234091.w014140.1 i).trans (map_one (w744206 _))))
    rw [det_mul, ← h, ← RingHom.map_det _ a, show PadicInt.toZModPow 1 a.det = 0 from (PadicInt.ker_toZModPow 1).ge (by
      rwa [pow_one, ← PadicInt.maximalIdeal_eq_span_p]), mul_zero, det_one] at e
    exact zero_ne_one e
  choose z hz using fun i => ZMod.intCast_surjective (PadicInt.toZModPow m (x i))
  have e : ∀ (x : w295602 n ℤ_[p]) (z : w295602 n ℤ), (∀ i, (z i : ZMod (p ^ m)) = PadicInt.toZModPow m (x i)) →
      w457948 m (ad L _ x) = w744206 _ (ad L ℤ z) := fun x z h => Matrix.ext fun _ _ => by simp [ad, Matrix.sum_apply, h, -zsmul_eq_mul]
  rw [map_mul, map_mul, e x z hz, e _ (u m *ᵥ z) fun i => by
    simp [mulVec, dotProduct, hz, show ∀ j, PadicInt.toZModPow m (a i j) = u m i j from congrFun₂ (h m) i], h, ← map_mul, ← map_mul]
  exact w234091.w014140.1 (k m z)

theorem w283685 (w127399 : w851932.w969626) (fin : w851932.w383877) (w748634 : w234091.w276988) : v692238 := fun D C k y l fl hk => by
  have p0 := pow_pos fl.1.pos
  choose! ρ h using fun σ (f : v050344 k σ) => show ∃ a : w427199 D.n ℤ_[l], ∀ u, C.w180751 σ y y u → ∀ m, w457948 m a = w744206 _ (u (l ^ m)) from
    let ⟨u, m⟩ := (w748634 D C k y hk).2.1 σ f
    (w831555 _ fun i => (C.wf _ _ _ _ m).2.2.2.1 _ _ (p0 (i + 1)) (pow_dvd_pow l i.le_succ)).imp fun _ e v m' i =>
      (e i).trans (w234091.w014140.1 ((fin D C k y hk _ (p0 i)).1 σ u v m m'))
  have mul : ∀ σ τ, v050344 k σ → v050344 k τ → ρ (σ * τ) = ρ σ * ρ τ := fun σ τ a b => w917942 fun m => by
    obtain ⟨u, c⟩ := (w748634 D C k y hk).2.1 σ a
    obtain ⟨v, d⟩ := (w748634 D C k y hk).2.1 τ b
    rw [map_mul, h σ a u c, h τ b v d, h _ ((w851932.v817048 k).mul_mem a b) _ (C.mul _ _ _ _ _ _ _ d c), map_mul]
  refine ⟨ρ, fun σ f => ?_, fun k' r m σ _ le w575353 f => ?_⟩
  · obtain ⟨u, c⟩ := (w748634 D C k y hk).2.1 σ f
    obtain ⟨v, -, e⟩ := C.inv _ _ _ _ c
    refine ⟨fun a => ⟨fun ⟨w, d, e⟩ => w917942 fun m => (w260972.1 (e m)).trans (h σ f w d m).symm, fun e => ⟨u, c, fun m =>
      w260972.2 (e ▸ h σ f u c m)⟩⟩, w714172 (h σ f u c) (e _ (p0 1)) fun m x => ((C.wf _ _ _ _ c).2.2.2.2 _ (p0 m) x).1, fun i => ?_,
      fun u c m => w260972.2 (h σ f u c m)⟩
    induction i with
    | zero => exact w917942 fun m => (h 1 (fun _ _ => rfl) _ ((C.one y hk.1 _ _).2 ⟨1, one_mem _,
        ((congrArg (· *ᵥ y) (w533388 (R := ℝ))).trans (one_mulVec y)).symm, fun _ _ => w608540⟩) m).trans ((map_one _).trans (map_one _).symm)
    | succ i e => rw [pow_succ, mul _ _ ((w851932.v817048 k).pow_mem f i) f, e, pow_succ]
  obtain ⟨-, E, _, e⟩ := fin D C k y hk _ (p0 m)
  obtain ⟨q, v, a, b, c⟩ := w127399 k' (k' ⊔ E) σ r inferInstance le_sup_left f w575353
  have g : v050344 (k' ⊔ E) (σ⁻¹ * v.σ) := fun z h => σ.symm_apply_eq.2 (c z h)
  have g' : v050344 k (σ⁻¹ * v.σ) := fun z h => g z ((le.trans le_sup_left) h)
  obtain ⟨u, d⟩ := (w748634 D C k y hk).2.1 _ g'
  refine ⟨q, v, a, b, w957279.2 ?_⟩
  rw [← mul_inv_cancel_left σ v.σ, mul _ _ (fun z h => f z (le h)) g', map_mul, h _ g' u d,
    show w744206 _ (u _) = 1 from (w234091.w014140.1 (e _ u (fun z h => g z (le_sup_right (a := k') h)) d)).trans (map_one (w744206 _)), mul_one]

theorem w124499 : w624765 := fun w748634 w109143 fin w113447 w408590 inr S w265582 D w996693 r₀ fr r2 y k w942729 hk => by
  obtain ⟨c, c', ζ, c0, z, w265582⟩ := w265582 D w996693 r₀ r2
  obtain ⟨N, w314287, g⟩ := (w113447 D _).1 k y hk
  obtain ⟨-, E, _, hE⟩ := fin D _ k y hk r₀ fr.1.pos
  have := hk.2.1
  have := IntermediateField.adjoin.finiteDimensional z.isIntegral
  have lv : ∀ γ ∈ D.w499190 3, w656176 ℂ γ ∈ w300119 D.L := fun γ m => by
    obtain ⟨ι⟩ := w581521.E.w628956.w332316 (p := 3)
    obtain ⟨a, b⟩ := ((w229411 D 3).1 γ).1 m
    refine inr D _ ⟨.of_mul_eq_one _ (w619373 γ).1, w787498 a⟩ ((congrArg w447817 (Matrix.ext fun _ _ => map_intCast
      ((ι.symm.toRingHom.comp (algebraMap ℚ_[3] _)).comp PadicInt.Coe.ringHom) _)).mp
      (w408590 _ 3 (ι.symm.toRingHom.comp (algebraMap _ _)) (w954871 3 γ.1) fun i i' => (IsUnit.mul_left_dvd (PadicInt.isUnit_iff.2
        (PadicInt.norm_natCast_eq_one_iff.2 (by decide : Nat.Coprime 3 2)))).2 ?_))
    simpa [one_apply] using Int.cast_dvd_cast (α := ℤ_[3]) _ _ (b i i')
  refine ⟨c, N * (c' + 3).factorial, k ⊔ E ⊔ .adjoin ℚ {ζ}, mul_pos w314287 (Nat.factorial_pos _), inferInstance, fun q v nd o => ?_⟩
  have ok := o.mono (le_sup_left.trans le_sup_left)
  obtain ⟨γ, m⟩ := (w748634 D _ k y hk).2.1 _ ok.v062926
  have w358612 : c' + 3 < q := not_le.1 fun h => nd ((Nat.dvd_factorial v.hp.1.pos h).mul_left N)
  obtain ⟨_, e, x, w, 𝔱, _, δ, h, -⟩ := w265582 q v y γ o.1 w942729 (hE _ _ (o.mono (le_sup_right.trans le_sup_left)).v062926 m) (by omega)
    ((o.mono le_sup_right).v062926 ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ)) (g q v (fun h => nd (h.mul_right _)) ok) m
  obtain ⟨e0, -, ho, fx, ⟨_, -, -, d0, -⟩, ⟨-, -, B, -, hB, -⟩, ⟨P, p1, p2⟩, eq⟩ := h.frob
  obtain ⟨-, a1, a2, -⟩ := w109143 D x h.tor.1.1 δ ho.1 d0 ((w934931 (W := LinearMap.eqLocus (w343542 δ).mulVecLin .id)).2
    (fun a b => (w506176 δ a).trans (congrArg w729349 (fx a b))) h.tor.1.2.2)
  refine ⟨e, c * e, δ, e0, mul_pos c0 e0, ⟨((isUnit_iff_isUnit_det δ).2 d0.isUnit).map (Rat.castHom ℂ).mapMatrix,
    w883293 (Rat.castHom ℂ) ho.1⟩, a1, fun b r => ⟨a2 b r, P, p1, ?_⟩, fun l fl j a lq ⟨u, m', ha⟩ => ?_⟩
  · have := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ δ (p := aeval (C ((q : ℚ) ^ c) * X) P) 
      ((aeval_algHom_apply ((aeval δ).restrictScalars ℤ) _ P).symm.trans ((congrArg (aeval · P) (by
        simp [Algebra.smul_def])).trans p2))) (mem_rootSet.1 r).2
    exact (congrArg (aeval · P) (by simp)).trans ((aeval_algHom_apply ((aeval b).restrictScalars ℤ) _ P).trans this)
  have cp := (Nat.coprime_primes fl.1 v.hp.1).2 lq
  have L : ∀ i, w692049.v080436 q (3 * l ^ i) := fun i => ⟨mul_pos three_pos (pow_pos fl.1.pos i), dvd_mul_right _ _,
    .mul_left ((Nat.coprime_primes Nat.prime_three v.hp.1).2 (by omega)) (cp.pow_left i)⟩
  obtain ⟨W, hW⟩ := w831555 (p := l) (fun i => (w (3 * l ^ i)).1) fun i => w825642 (dvd_mul_left _ 3)
    ((h.w555095 _ (L i)).2 _ (L _) (mul_dvd_mul_left 3 (pow_dvd_pow l i.le_succ)))
  have w841399 := w714172 (L := D.L) hW (v := (w (3 * l ^ 1))⁻¹.1) (by rw [Units.inv_mul]; exact w608540) fun i x =>
    (((w229411 D 3).1 _).1 (h.w555095 _ (L i)).1).1.1 x ▸ w608540
  have w399938 : ∀ A : w427199 D.n ℤ, w874362 j (w954871 l A) = A.map Int.cast := fun A => Matrix.ext fun _ _ =>
    map_intCast (j.comp PadicInt.Coe.ringHom) _
  refine ⟨w874362 j W, ?_, ?_⟩
  · have i := lv _ (inv_mem (h.w555095 _ (L 2)).1)
    rw [← one_mul (w874362 j W), ← (w619373 (w (3 * l ^ 2))).1, mul_assoc]
    refine mul_mem (lv _ (h.w555095 _ (L 2)).1) (inr D _ ⟨(IsUnit.of_mul_eq_one _ (w619373 _).1).mul (w841399.1.map _),
      (w857745 i).1.mul (w883293 _ w841399.2)⟩ ((congrArg w447817 ((map_mul (w874362 j) _ W).trans (congrArg (· * _) (w399938 _)))).mp
        (w408590 _ l j _ fun s t => (v740357 l).trans (w957279.2 ?_ s t))))
    rw [map_mul, w885975, hW, ← map_mul, Units.inv_mul, map_one, map_one]
  generalize w644468 : q ^ _ = d at hB
  have k : W * w954871 l B = d • (a ^ (c * e) * W) := w917942 fun i => by
    obtain ⟨s, A, hA⟩ := eq _ (L i)
    have t : q ^ s • ((w (3 * l ^ i)).1 * B - d • (γ (3 * l ^ i) ^ (c * e) * (w (3 * l ^ i)).1)) = l ^ i • (3 * d) • A :=
      Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective (show (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _ by
        rw [map_nsmul, map_sub, map_mul _ _ B, map_nsmul, map_nsmul, map_nsmul, show (Int.castRingHom ℚ).mapMatrix B = _ from hB,
          mul_smul_comm]
        simp only [← Nat.cast_smul_eq_nsmul ℚ]
        push_cast at hA ⊢
        linear_combination (norm := skip) (d : ℚ) • hA
        simp only [RingHom.mapMatrix_apply, Int.coe_castRingHom, w692049.w277309]
        module)
    replace t := congrArg (w744206 (l ^ i)) t
    rw [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (l ^ i)), ← Nat.cast_smul_eq_nsmul (ZMod (l ^ i)) (l ^ i),
      ZMod.natCast_self, zero_smul, ((ZMod.isUnit_iff_coprime _ _).2 (cp.symm.pow s i)).smul_eq_zero, map_sub, sub_eq_zero] at t
    rw [map_mul, map_nsmul, map_mul, map_pow, w885975, hW, w260972.1 (ha i), ← map_mul, t, map_nsmul, map_mul, map_pow,
      show w744206 (l ^ i) (u _) = w744206 _ (γ (3 * l ^ i)) from w234091.w014140.1 (w917721 ((fin D _ k y hk _ (pow_pos fl.1.pos i)).1 _ _ _ m' m)
        (((S.C D).wf _ _ _ _ m).2.2.2.1 _ _ (L i).1 (dvd_mul_left _ 3)))]
  replace k := congrArg (w874362 j) k
  rw [map_mul, map_nsmul, map_mul, map_pow, w399938, show B.map Int.cast = (d : ℂ) • v083616 δ ^ e from .trans (Matrix.ext fun s t => by
    simpa [w692049.w277309] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ hB s t)) (congrArg _ (map_pow (Rat.castHom ℂ).mapMatrix δ e)),
    mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ] at k
  exact smul_right_injective _ (Nat.cast_ne_zero.2 (w644468 ▸ pow_ne_zero _ v.hp.1.ne_zero)) k

end w581521.w975152.K

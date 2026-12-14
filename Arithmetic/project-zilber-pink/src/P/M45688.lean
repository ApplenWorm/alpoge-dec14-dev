import P.M28043

set_option autoImplicit false
noncomputable section
namespace w581521.w248003.A
open Matrix Filter Topology IsUltrametricDist w581521.L w581521.E.w590302 Module
open NormedSpace (exp)
open E (v734540 w265173 w625294)
open w209888 (w579530 w361079)
open E.w541783 (v424036)
variable {l : ℕ} [Fact l.Prime] {D : w063846} {π π' : w427199 D.n ℚ}

theorem w625701 (r : v667774 D.L π π') (mk : w167885 D.n) {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {y : w295602 D.n ℝ} (hy : y ∈ D.X)
    (ny : ad D.L ℝ y * v083616 ℝ π = v083616 ℝ π * ad D.L ℝ y) {s s' : w427199 D.n ℚ_[l]} (i : s * s' = 1)
    (as : w228282 D.L (v083616 ℚ_[l] π) (v083616 ℚ_[l] π') s) {a : w295602 D.n ℚ_[l]} (w845128 : a ∈ LinearMap.range (v083616 ℚ_[l] π).mulVecLin) (w173738 : ‖a‖ ≤ 1)
    (h : ∀ b ∈ LinearMap.range (v083616 ℚ_[l] π).mulVecLin, (ad D.L ℚ_[l] a *ᵥ ad D.L ℚ_[l] a *ᵥ b = 0 → ad D.L ℚ_[l] a *ᵥ b = 0) ∧
      (ad D.L ℚ_[l] a *ᵥ b = 0 → s *ᵥ b = b ∧ ∀ b' ∈ LinearMap.range (v083616 ℚ_[l] π).mulVecLin, ad D.L ℚ_[l] a *ᵥ b' = 0 →
        ad D.L ℚ_[l] b *ᵥ b' = 0)) {ε : ℝ} (e : 0 < ε) :
    ∃ τ ∈ w265173 D l M, ∃ (j : ℕ) (v v' w : w427199 D.n ℚ_[l]), 0 < j ∧ v * v' = 1 ∧ w228282 D.L (v083616 ℚ_[l] π) (v083616 ℚ_[l] π') v ∧ ‖v - 1‖ < ε ∧
      w228282 D.L (v083616 ℚ_[l] π) (v083616 ℚ_[l] π') w ∧ ‖w - 1‖ < ε ∧ v083616 ℚ_[l] τ = v * s ^ j * v' * w := by
  have w072722 := r.map ℚ_[l]
  obtain ⟨b, w747348, dec⟩ := w248529 (w072722.v056009 a w845128) fun x m => (h x m).1
  have w456816 : ∀ (K : Type) [Field K] (P P' : w427199 D.n K), v667774 D.L P P' → (w825663 D.L K).det ≠ 0 → ∀ x,
      ad D.L K ((P + P' * (1 - P)) *ᵥ x) * P = P * ad D.L K ((P + P' * (1 - P)) *ᵥ x) := fun K _ P P' r u x => by
    rw [add_mulVec, ← mulVec_mulVec, w512220, add_mul, mul_add, r.sub, (r.w597550 u _).1, (r.w597550 u _).2]
  let V : Submodule ℝ (w295602 D.n ℝ) := (w768082 (v083616 ℝ π) 0).toSubmodule.comap (w447472 D.L ℝ)
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = π + π' * (1 - π) := ⟨_, rfl⟩
  have w872913 : v083616 ℝ Θ = v083616 ℝ π + v083616 ℝ π' * (1 - v083616 ℝ π) := by rw [hΘ, map_add, map_mul, map_sub, map_one]
  have ty : v083616 ℝ Θ *ᵥ y = y := by
    rw [w872913, add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, (r.map ℝ).w433060 _ ((r.map ℝ).v089970 ny), add_sub_cancel]
  have w456038 : Continuous fun t : w295602 D.n ℝ => v083616 ℝ Θ *ᵥ t := continuous_const.matrix_mulVec continuous_id
  have w450000 := (w456038.subtype_mk (p := (· ∈ V)) fun t => ⟨w872913 ▸ w456816 ℝ _ _ (r.map ℝ) (w084195 D.mem) t, mul_zero _⟩).tendsto' y
    ⟨y, ny, mul_zero _⟩ (Subtype.ext ty)
  have w475049 : Tendsto (fun t => ‖v083616 ℚ_[l] π *ᵥ t - a‖) (𝓝 a) (𝓝 0) :=
    ((continuous_const.matrix_mulVec continuous_id).sub continuous_const).norm.tendsto' a 0
      (norm_eq_zero.2 (sub_eq_zero.2 (w072722.v509008.1 w845128)))
  obtain ⟨t, ⟨⟨x, -, hx, w733626, w370229⟩, pd⟩, d1, d2⟩ := w788783 ((w450000.eventually (w623611 (V := V) hy (fun x a z b => by
      show ad D.L ℝ (ad D.L ℝ x *ᵥ z) ∈ w768082 _ _
      rw [w343292]; exact sub_mem ((w768082 (v083616 ℝ π) 0).mul_mem' a b) ((w768082 (v083616 ℝ π) 0).mul_mem' b a)) _ univ_mem)).and
      ((w456038.tendsto' y y ty).eventually (w864904 (connectedComponentIn_subset _ _ hy))))
    (((w475049.const_mul (b ^ 4)).eventually (gt_mem_nhds ((mul_zero _).trans_lt (pow_pos (w575353 (l := l)) 3)))).and
      ((w475049.const_mul b).eventually (gt_mem_nhds ((mul_zero _).trans_lt e))))
  simp only [w242750] at w370229 pd
  obtain ⟨v, ⟨w573381, ev⟩, w269440⟩ := w033156 w845128 ⟨_, rfl⟩ w072722.v056009 w747348 w173738 (fun x m z m' => ((h x m.1).2 m.2).2 z m'.1 m'.2) dec d1.le
  obtain ⟨v', w136914, -⟩ := w150580 w573381
  have w691979 := w544353 w573381 fun x m => w072722.v430934 (w072722.v509008.1 m)
  have w037855 := mul_eq_one_comm.1 w136914
  have w408590 := hΘ ▸ w456816 ℚ _ _ r (w084195 D.mem) t
  have w776711 : ∀ z, v083616 ℚ_[l] π *ᵥ z = z → (ad D.L ℚ_[l] fun i => ((Θ *ᵥ t) i : ℚ_[l])) *ᵥ z = 0 →
      ∃ u ∈ LinearMap.range (v083616 ℚ_[l] π).mulVecLin ⊓ w595371 D.L a, v *ᵥ u = z := fun z m hz => ev.ge ⟨w072722.v509008.2 m, by
    rwa [← w072722.act' (by rw [← w022520, ← map_mul, w408590, map_mul]) m, w242750, mulVec_mulVec, hΘ, mul_add, ← mul_assoc, r.o, zero_mul, add_zero,
      r.id, ← w242750] at hz⟩
  obtain ⟨τ, w966285, j, w, w271445, w661122, w080424, w353366⟩ := w841319 r mk M0 c hx w408590 w733626.1 w370229 pd (s := v * s * v') (s' := v * s' * v')
    (by rw [mul_assoc, mul_assoc v s', ← mul_assoc v', w037855, one_mul, mul_assoc, ← mul_assoc s, i, one_mul, w136914])
    ((w691979.mul as).mul (w691979.v308409 w136914)) (fun z m hz => by
      obtain ⟨u, mu, rfl⟩ := w776711 z m hz
      refine ⟨by rw [mulVec_mulVec, mul_assoc, w037855, mul_one, ← mulVec_mulVec, ((h u mu.1).2 mu.2).1], fun z' m' hz' => ?_⟩
      obtain ⟨u', mu', rfl⟩ := w776711 z' m' hz'
      rw [← w573381.1.w059037, ((h u mu.1).2 mu.2).2 u' mu'.1 mu'.2, mulVec_zero]) e
  exact ⟨τ, w966285, j, v, v', w, w271445, w136914, w691979, w269440.trans_lt d2, w661122, w080424, by rw [w353366, w833109 w136914 w037855]⟩

omit [Fact l.Prime] in
theorem w190218 {K : Type} [Field K] [CharZero K] {U : w508236 D.n} (h : ∀ x, x ∈ U ↔ π *ᵥ x = x) {z : w295602 D.n K} :
    z ∈ Submodule.span K ((fun (x : w295602 D.n ℚ) i => (x i : K)) '' (U : Set _)) ↔ v083616 K π *ᵥ z = z :=
  ⟨fun m => (Submodule.span_le (p := LinearMap.eqLocus (v083616 K π).mulVecLin LinearMap.id)).2 (by
    rintro _ ⟨x, m, rfl⟩; exact (w242750 π x).trans (by rw [(h x).1 m]; rfl)) m,
    fun e => w395428.2 fun φ => (h _).2 (by rw [← w246652, e])⟩

omit [Fact l.Prime] in
theorem w265092 (w924829 : F.w311857) (w485162 : F.w814132) (w236842 : w519620) (w293067 : w810138.w883958) (w079641 : w810138.v972529) : w361079 := by
  intro D U y l _ M Z₀ ht M0 c mZ w618098 ε₀ e₀
  have p0 := (Fact.out : l.Prime).pos
  obtain ⟨π, π', r, mU, w922812⟩ := w343748 w924829 w485162 ht
  have w072722 := r.map ℚ_[l]
  have ny := (r.map ℝ).w831843 (w084195 D.mem) (y := y) fun x => (w190218 mU).1 (w922871 ht.1.2.2 _ ((w190218 mU).2 ((r.map ℝ).pp x)))
  obtain ⟨C, hC⟩ : ∃ C : Submonoid (w427199 D.n ℚ_[l]), ∀ g, g ∈ C ↔
      g ∈ closure (w646542 D.L (v083616 ℚ_[l] π) (v083616 ℚ_[l] π') (v482476 l D M) : Set (w427199 D.n ℚ_[l])) :=
    ⟨(w646542 D.L _ _ (v482476 l D M)).topologicalClosure, fun _ => Iff.rfl⟩
  obtain ⟨ε, e, e1, w382577⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ g, w228282 D.L (v083616 ℚ_[l] π) (v083616 ℚ_[l] π') g → ‖g - 1‖ < ε → g ∈ C := by
    obtain ⟨ε, e, H⟩ := w694385 (l := l) r M0 fun x m => w236842 D U y π π' ht r mU w922812 x ((mU x).2 m)
    refine ⟨min ε 1, lt_min e one_pos, min_le_right _ _, fun g a d => (hC g).2 (Metric.mem_closure_iff.2 fun ε' e' => ?_)⟩
    obtain ⟨g', ⟨_, ⟨γ, m, rfl⟩, k⟩, d'⟩ := H g a (d.le.trans (min_le_left _ _)) ε' e'
    exact ⟨g', ⟨_, ⟨_, w573008 p0 m, (E.w541783.w877267 γ).symm⟩, k⟩, by rwa [dist_comm, dist_eq_norm]⟩
  have w563869 : ∀ g g', w228282 D.L (v083616 ℚ_[l] π) (v083616 ℚ_[l] π') g → ‖g - 1‖ < ε → g * g' = 1 → g' ∈ C := fun g g' a d i => by
    obtain ⟨_, i', -, n'⟩ := w244725 (d.trans_le e1)
    rw [← left_inv_eq_right_inv (mul_eq_one_comm.1 i) i'] at n'
    refine w382577 g' (a.v308409 i) ?_
    rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
    exact (w962180 n' _).trans_lt d
  have main : ∀ Z, v083616 ℚ_[l] π *ᵥ Z = Z → IsNilpotent (ad D.L ℚ_[l] Z) → IsNilpotent.exp (ad D.L ℚ_[l] Z) ∈ C := fun Z mZ nil => by
    obtain ⟨h, li, t, w512847⟩ := v545618 D.mem w072722 mZ nil
    obtain ⟨a, w845128, ha⟩ := w280993 w072722.v056009 (fun y m k => w145796 (w084195 D.mem) fun x => by
      rw [← w072722.v509008.1 m, ← w072722.v027078, w198395]; exact k _ ⟨_, rfl⟩) (h := v083616 ℚ_[l] π *ᵥ h) ⟨_, rfl⟩
    obtain ⟨k, hk⟩ := (v952861 (l := l) ‖a‖ one_pos).exists
    have t0 : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero k w702372
    have w794211 : ∀ (j : ℕ) b, v083616 ℚ_[l] π *ᵥ b = b → ad D.L ℚ_[l] (v083616 ℚ_[l] π *ᵥ h) ^ j *ᵥ b = ad D.L ℚ_[l] h ^ j *ᵥ b := fun j => by
      induction j with
      | zero => simp
      | succ j ih => intro b m; rw [pow_succ, pow_succ, ← mulVec_mulVec, ← mulVec_mulVec, w072722.act' li.1 m, ih _ (w072722.w059037 li.1 m)]
    have w109143 : ∀ (s : w427199 D.n ℚ_[l]) (u : ℚ_[l]), w954675 D.L s → (∀ k, ∀ w ∈ w654877 (ad D.L ℚ_[l] h) k, s *ᵥ w = u ^ k • w) →
        w228282 D.L (v083616 ℚ_[l] π) (v083616 ℚ_[l] π') s := fun s u as hs => ⟨as, w582071 t fun k w m => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hs k w m, mulVec_smul]
      exact hs k _ (w719129.2 (by rw [mulVec_mulVec, li.1, ← mulVec_mulVec, w719129.1 m, mulVec_smul])), ext_iff_mulVec.2 fun x => by
      rw [← mulVec_mulVec, hs 0 _ (w719129.2 (by rw [mulVec_mulVec, li.2]; simp)), zpow_zero, one_smul]⟩
    obtain ⟨s, as, hs⟩ := w026410 t (w702372 (l := l))
    obtain ⟨s', w043480, hs'⟩ := w026410 t (inv_ne_zero (w702372 (l := l)))
    have i : s * s' = 1 := w582071 t fun k w m => by
      rw [← mulVec_mulVec, hs' k w m, mulVec_smul, hs k w m, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ w702372, _root_.one_zpow,
        one_smul, one_mulVec]
    have w857491 : ∀ (s s' : w427199 D.n ℚ_[l]) (u : ℚ_[l]), s * s' = 1 → w954675 D.L s → (∀ k, ∀ w ∈ w654877 (ad D.L ℚ_[l] h) k, s *ᵥ w = u ^ k • w) →
        ∃ j, 0 < j ∧ s ^ j ∈ C := fun s s' u i as hs => by
      obtain ⟨τ, m, j, v, v', w, w271445, w136914, w691979, w269440, w661122, w080424, e2⟩ := w625701 r (R.w410811 w293067 w079641 _) M0 c ht.1.1 ny i (w109143 s u as hs)
        (Submodule.smul_mem _ ((l : ℚ_[l]) ^ k) w845128) (by rw [norm_smul, norm_pow]; exact hk.le) (fun b w841755 => by
          simp only [w758509, smul_mulVec, mulVec_smul, smul_eq_zero_iff_right t0]
          refine ⟨(ha b w841755).1, fun z => ⟨?_, ((ha b w841755).2 z).2⟩⟩
          obtain ⟨j, hj⟩ := ((ha b w841755).2 z).1
          rw [hs 0 b (w450790 t j (w794211 j b (w072722.v509008.1 w841755) ▸ hj)), zpow_zero, one_smul]) e
      obtain ⟨w', w507647, -⟩ := w244725 (w080424.trans_le e1)
      have := C.mul_mem (w563869 v v' w691979 w269440 w136914) (C.mul_mem (C.mul_mem ((hC _).2 (subset_closure ⟨_, ⟨τ, m, rfl⟩,
        e2 ▸ ((w691979.mul ((w109143 s u as hs).pow j)).mul (w691979.v308409 w136914)).mul w661122, 1, w065886.v122109, (mul_one _).symm⟩)) (w563869 w w' w661122 w080424 w507647))
        (w382577 v w691979 w269440))
      rw [e2, mul_assoc _ w, w507647, mul_one, mul_assoc _ v', mul_eq_one_comm.1 w136914, mul_one, ← mul_assoc, mul_eq_one_comm.1 w136914,
        one_mul] at this
      exact ⟨j, w271445, this⟩
    obtain ⟨j, w271445, w353001⟩ := w857491 s s' _ i as hs
    obtain ⟨j', w001667, w313617⟩ := w857491 s' s _ (mul_eq_one_comm.1 i) w043480 hs'
    have e2 : ∀ i : ℕ, s ^ i *ᵥ Z = (l : ℚ_[l]) ^ (2 * i) • Z := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ s, ← mulVec_mulVec, hs 2 Z w512847, mulVec_smul, ih, smul_smul, zpow_ofNat, ← pow_add, add_comm, mul_add]
    obtain ⟨N, hN⟩ := eventually_atTop.1 (v952861 (l := l) ‖Z‖ (lt_min e (pow_pos (w575353 (l := l)) 2)))
    have d := hN (2 * (j * j' * N)) ((Nat.le_mul_of_pos_left N (mul_pos w271445 w001667)).trans (Nat.le_mul_of_pos_left _ two_pos))
    rw [← norm_pow, ← norm_smul, ← e2] at d
    obtain ⟨h1, h2, -⟩ := w777300 (L := D.L) (w072722.v509008.2 (by rw [e2, mulVec_smul, mZ])) (d.le.trans (min_le_right _ _))
    have m1 := w382577 _ (w544353 h1 fun x m => w072722.v430934 (w072722.v509008.1 m)) (h2.trans_lt (d.trans_le (min_le_left _ _)))
    have w919495 := pow_mul_pow_eq_one (j * j' * N) i
    rw [(w011938 as _).w819044 w919495, w760162 nil w919495] at m1
    have w066881 := C.pow_mem w353001 (j' * N)
    have w894543 := C.pow_mem w313617 (j * N)
    rw [← pow_mul, ← mul_assoc] at w066881 w894543
    rw [mul_comm j'] at w894543
    have := C.mul_mem w894543 (C.mul_mem m1 w066881)
    rwa [mul_assoc _ (s' ^ _), mul_eq_one_comm.1 w919495, mul_one, ← mul_assoc, mul_eq_one_comm.1 w919495, one_mul] at this
  obtain ⟨N, hN⟩ := (v952861 (l := l) ‖IsNilpotent.exp (ad D.L ℚ_[l] Z₀)‖ e₀).exists
  obtain ⟨Z, rfl⟩ : ∃ Z, Z₀ = (l : ℚ_[l]) ^ N • Z := ⟨_, (smul_inv_smul₀ (pow_ne_zero N w702372) _).symm⟩
  have nil : IsNilpotent (ad D.L ℚ_[l] Z) := by
    have := w618098.smul ((l : ℚ_[l]) ^ N)⁻¹
    rwa [w758509, inv_smul_smul₀ (pow_ne_zero N w702372)] at this
  have f670928 : ∀ m : ℕ, IsNilpotent.exp (ad D.L ℚ_[l] Z) ^ m = IsNilpotent.exp (ad D.L ℚ_[l] ((m : ℚ_[l]) • Z)) := fun m => by
    rw [w758509]
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, Nat.cast_succ, add_smul, one_smul, IsNilpotent.exp_add_of_commute ((Commute.refl _).smul_left _)
        (nil.smul _) nil]
  rw [← Nat.cast_pow, ← f670928] at hN ⊢
  obtain ⟨_, d, _, ⟨α, m, rfl⟩, a, ζ, z, rfl⟩ := mem_closure_iff_nhds.1 ((hC _).1 (main Z (smul_right_injective _ (pow_ne_zero N (w702372 (l := l)))
    ((mulVec_smul _ _ _).symm.trans ((w190218 mU).1 mZ))) nil)) _ (Metric.tendsto_nhds.1 ((continuous_pow (l ^ N)).tendsto _) ε₀ e₀)
  obtain ⟨-, ζ', z', i⟩ := z.v308409
  obtain ⟨β, w142726, eβ⟩ := (v482476 l D M).pow_mem ⟨α, m, rfl⟩ (l ^ N)
  have w327383 := eβ ▸ a.pow (l ^ N)
  have inj : Function.Injective (v083616 (n := D.n) ℚ_[l]) := Matrix.map_injective Rat.cast_injective
  have w747348 : β * π = π * β := inj (by rw [map_mul, map_mul, w327383.2.1])
  have w583709 : β * π' = π' := inj (by rw [map_mul, w327383.2.2])
  obtain ⟨-, β', -, w205191, -⟩ := (w933283 p0).1 w142726
  refine ⟨β, w142726, fun x k => by rw [← (w922812 x).1 k, mulVec_mulVec, w583709], Submodule.eq_of_le_of_finrank_eq (by
    rintro _ ⟨x, k, rfl⟩
    exact (mU _).2 (by rw [mulVecLin_apply, mulVec_mulVec, ← w747348, ← mulVec_mulVec, (mU x).1 k])) (w562438 fun x _ k => by
      rw [← one_mulVec x, ← mul_eq_one_comm.1 w205191, ← mulVec_mulVec, k, mulVec_zero]), (w015743 e₀).1 ?_⟩
  rw [Set.mem_setOf_eq, dist_eq_norm, Commute.mul_pow (z.2.2 _ a), eβ] at d
  generalize IsNilpotent.exp (ad D.L ℚ_[l] Z) ^ l ^ N = G at d hN
  rw [show v734540 β - G = (v083616 ℚ_[l] β * ζ ^ l ^ N - G) * ζ' ^ l ^ N + G * (ζ' ^ l ^ N - 1) by
    rw [sub_mul, mul_assoc, pow_mul_pow_eq_one _ i, mul_one, mul_sub, mul_one, sub_add_sub_cancel]; rfl]
  refine (norm_add_le_max _ _).trans_lt (max_lt ((w962180 (pow_mem (S := v142819 D.n l) z'.v308409.1 _) _).trans_lt d)
    ((norm_mul_le _ _).trans_lt (lt_of_le_of_lt ?_ hN)))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((w499629 z'.2.1 N).trans (pow_le_pow_of_le_one w575353.le v385814.le N.le_succ)) (norm_nonneg _)

end w581521.w248003.A

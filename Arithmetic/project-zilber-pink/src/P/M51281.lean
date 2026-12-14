import P.M61463
import P.M06423
import P.M58449

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.M
open Matrix Filter Topology w581521.L w581521.E w581521.E.w590302
open W (w997872 w093127 w039537 w921278 w739545)
variable {D : w063846} {r M : ℕ} [hr : Fact r.Prime] {α β : w427199 D.n ℚ}

theorem w694301 {x : ℚ} {q : ℕ} {z : ℤ} (q0 : 0 < q) (h : q * x = z) : x.den ∣ q := by
  have := Rat.den_dvd z q
  rwa [Rat.divInt_eq_div, ← h, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 q0.ne'), Int.natCast_dvd_natCast] at this
theorem w648319 {x : ℚ} {q : ℕ} (h : x.den ∣ q) : ∃ z : ℤ, q * x = z :=
  h.elim fun c e => ⟨c * x.num, by rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]; push_cast; ring⟩
theorem v654344 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : w295602 D.n R) : (ad D.L R x).map φ = ad D.L S (φ ∘ x) := by
  ext; simp only [ad, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_intCast, Function.comp]
theorem w683174 {n : ℕ} : Function.Injective (v734540 (l := r) (n := n)) := Matrix.map_injective Rat.cast_injective
theorem w492209 (a : α ∈ w265173 D r M) (b : β ∈ w265173 D r M) : α * β ∈ w265173 D r M :=
  let ⟨_, c, e⟩ := (v482476 r D M).mul_mem ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
  w683174 (r := r) ((map_mul (v083616 ℚ_[r]) α β).trans e) ▸ c
theorem w203602 (a : α ∈ w265173 D r M) : ∃ β ∈ w265173 D r M, α * β = 1 := by
  obtain ⟨h, β, B, i, a1, a2, a3, e⟩ := (w933283 hr.1.pos).1 a
  have i' : w343542 α * w343542 β = 1 := by rw [← w932100, i, w261683]
  refine ⟨β, (w933283 hr.1.pos).2 ⟨⟨w954675.v308409 h.1 i, (inv_eq_right_inv i' ▸ w964983.P.w049875 ⟨⟨isUnit_det_of_right_inverse i', w381899 h⟩, h.2⟩).2⟩,
    α, -(B * β), mul_eq_one_comm.1 i, a2, a1, fun p q => neg_mem (a3.mul a2 p q), ?_⟩, i⟩
  rw [← i, e, add_mul, one_mul, smul_mul_assoc, smul_neg, add_neg_cancel_right]
theorem w326063 (w080042 : 3 < r) (w857745 : ∀ α (q : ℕ), D.v463352 D α → q.Coprime 3 → IsIntegral ℤ (((q : ℚ) / 3) • (α - 1)) → w093127 α ∈ w997872 D)
    (a : α ∈ w265173 D r 3) : w093127 α ∈ w997872 D := by
  obtain ⟨j, A, e⟩ := a.2.2
  refine w857745 α (r ^ j) (w998394 a) (((Nat.coprime_primes hr.1 Nat.prime_three).2 w080042.ne').pow_left j) ?_
  rw [div_eq_inv_mul, mul_smul, Nat.cast_pow, e, Nat.cast_ofNat, inv_smul_smul₀ three_ne_zero]
  exact A.isIntegral.map (v930430 ℚ).toIntAlgHom
theorem w142815 (a : α ∈ w265173 D r M) {B : ℕ} (w858269 : B ≠ 0) (h : ‖v734540 (l := r) α‖ ≤ B) : w921278 (B * r) α := by
  obtain ⟨-, _, _, -, a1, -⟩ := (w933283 hr.1.pos).1 a
  refine ⟨r ^ (Nat.log r B + 1), pow_pos hr.1.pos _, Nat.mul_le_mul_right r (Nat.pow_log_le_self r w858269), fun p q =>
    (w573527 (mul_mem (natCast_mem _ _) (a1 p q)) ?_).elim fun z => w694301 (pow_pos hr.1.pos _)⟩
  rw [Rat.cast_mul, norm_mul, Rat.cast_natCast, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_one₀ (pow_pos (Nat.cast_pos.2 hr.1.pos) _)]
  exact ((w968726 (Nat.cast_nonneg B)).1 h p q).trans (by exact_mod_cast (Nat.lt_pow_succ_log_self hr.1.one_lt B).le)
theorem w789942 {j : ℕ} {γ : w473129 D.n} (m : γ ∈ D.w499190 (3 * r ^ j)) : ‖v734540 (l := r) (w277309 γ) - 1‖ ≤ ‖(r : ℚ_[r])‖ ^ j := by
  choose B hB using (((w229411 D _).1 γ).1 m).2
  have e : γ.1 - 1 = ((r : ℤ) ^ j) • ((3 : ℤ) • of B) := Matrix.ext fun p q => (hB p q).trans (by simp; ring)
  rw [show v734540 (w277309 γ) = v930430 ℚ_[r] γ.1 from w541783.w877267 γ, ← (v930430 ℚ_[r]).map_one, ← map_sub, e, w669053, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (nz _)).trans_eq (by simp)
theorem w639864 (w080042 : 3 < r) (a : α ∈ w265173 D r 3) {j : ℕ} (h : ‖v734540 (l := r) α - 1‖ < ‖(r : ℚ_[r])‖ ^ j) : ∃ γ ∈ D.w499190 (3 * r ^ j), w277309 γ = α := by
  obtain ⟨β, b, i⟩ := w203602 a
  obtain ⟨-, _, B, -, a1, -, a3, e⟩ := (w933283 hr.1.pos).1 a
  obtain ⟨-, _, _, -, w747348, -⟩ := (w933283 hr.1.pos).1 b
  obtain ⟨v, w136914, n1, w570428⟩ := w244725 (h.trans_le (pow_le_one₀ w575353.le v385814.le))
  obtain rfl : v = v734540 β := (inv_eq_right_inv w136914).symm.trans (inv_eq_right_inv ((map_mul (v083616 ℚ_[r]) α β).symm.trans (by rw [i, map_one])))
  choose A hA using fun p q => w573527 (a1 p q) ((w968726 zero_le_one).1 n1 p q)
  choose A' hA' using fun p q => w573527 (w747348 p q) ((w968726 zero_le_one).1 w570428 p q)
  obtain rfl : α = v930430 ℚ (of A) := Matrix.ext hA
  obtain rfl : β = v930430 ℚ (of A') := Matrix.ext hA'
  have w174531 : Function.Injective (v930430 ℚ (n := D.n)) := Matrix.map_injective Int.cast_injective
  have i' : of A * of A' = 1 := w174531 (by rw [map_mul, i, map_one])
  have c : ∀ x, v930430 ℚ (ad D.L ℤ x) = ad D.L ℚ (Int.castRingHom ℚ ∘ x) := v654344 _
  have iR : v930430 ℝ (of A) * w343542 (v930430 ℚ (of A')) = 1 :=
    (congrArg (· * w343542 (v930430 ℚ (of A'))) (w743660 (K := ℝ) _).symm).trans ((w932100 _ _).symm.trans (by rw [i, w261683]))
  refine ⟨⟨_, _, i', mul_eq_one_comm.1 i'⟩, ((w229411 D _).1 _).2 ⟨⟨?_, subset_antisymm ?_ ?_⟩, ?_⟩, rfl⟩
  · refine fun x => w174531 ?_
    rw [map_mul, map_mul, c, c, a.1.1]
    exact congrArg (ad D.L ℚ · * _) (funext fun k => (RingHom.map_mulVec _ _ x k).symm)
  · rintro _ ⟨y, m, rfl⟩
    exact Set.mem_of_eq_of_mem (congrArg (· *ᵥ y) (w743660 (K := ℝ) _).symm) (a.1.2 y m)
  · exact fun y m => ⟨_, b.1.2 y m, (mulVec_mulVec y _ _).trans ((congrArg (· *ᵥ y) iR).trans (one_mulVec y))⟩
  intro p q
  have e1 : (((of A - 1 : w427199 D.n ℤ) p q : ℤ) : ℚ) = (3 : ℕ) * B p q :=
    congrFun₂ (show v930430 ℚ (of A - 1) = ((3 : ℕ) : ℚ) • B by rw [map_sub, map_one, e, add_sub_cancel_left]) p q
  have e2 := ((w015743 (pow_pos w575353 j)).1 h p q).le
  rw [show v734540 (v930430 ℚ (of A)) = v930430 ℚ_[r] (of A) from w743660 _, ← (v930430 ℚ_[r]).map_one, ← map_sub] at e2
  obtain ⟨k, z, w694113⟩ := a3 p q
  have cp : ∀ k, IsCoprime ((3 : ℕ) : ℤ) (r ^ k) := fun k =>
    (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes Nat.prime_three hr.1).2 w080042.ne)).pow_right
  rw [Nat.cast_mul, Nat.cast_pow]
  exact (cp j).mul_dvd ((cp k).dvd_of_dvd_mul_left ⟨z, Int.cast_injective (α := ℚ) (by
    rw [Int.cast_mul, e1, Int.cast_mul, ← w694113]; push_cast; ring)⟩) (w269440 e2)

omit hr in
theorem w717044 (num : w181703) (tr : w975152) (w357546 : w584338) {D₀ : w063846} (s₀ : W.v699051 D₀) {y₀} (hy : y₀ ∈ D₀.X) (n : ℕ) : ∃ d : ℕ, ∀ D ι (X : ℕ),
    W.v699051 D → D.n ≤ n → W.w748115 D₀ D ι X X → w739545 D (2 * (d * X) ^ 2) (w039537 ι y₀) := by
  obtain ⟨c, c0, num⟩ := num n
  have ev : ∀ m : Fin (n + 1), ∀ᶠ t in 𝓝 y₀, ∀ D ι (X : ℕ), W.v699051 D → D.n = m → W.w748115 D₀ D ι X X →
      256 * c * w770535 D (w039537 ι y₀) (w039537 ι (t - y₀)) < 1 := fun m => by
    by_cases! h : ∀ D ι (X : ℕ), W.v699051 D → D.n = m → ¬ W.w748115 D₀ D ι X X
    · exact .of_forall fun _ D ι X a b c => (h D ι X a b c).elim
    obtain ⟨D', ι', X', a', b', c'⟩ := h
    have k : Continuous fun t => w039537 ι' (t - y₀) := continuous_const.matrix_mulVec (continuous_sub_right y₀)
    filter_upwards [(((k.dotProduct ((continuous_const (y := D'.w569409 (w039537 ι' y₀))).matrix_mulVec k)).const_mul (256 * c : ℝ)).tendsto
      y₀).eventually_lt_const (u := 1) (by simp [w039537])] with t l D ι X a b d
    obtain ⟨g, g1, g2, -⟩ := w357546 D₀ D ι D' ι' _ _ _ _ s₀ a a' d c' (b.trans b'.symm)
    have e : ∀ v, g *ᵥ w039537 ι v = w039537 ι' v := fun v => (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) g2)
    rwa [← (tr D D' g g1).2.1, e, e]
  obtain ⟨t, ht⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds (eventually_all.2 ev)
  refine ⟨∏ i, (t i).den, fun D ι X sp le w910061 => ⟨w910061.2.2.2.1 _ hy, fun a a0 => ?_⟩⟩
  replace ht : 256 * c * w770535 D (w039537 ι y₀) (w343542 ι *ᵥ (w729349 t - y₀)) < 1 := ht ⟨D.n, Nat.lt_succ_of_le le⟩ D ι X sp rfl w910061
  obtain ⟨⟨q, q0, w388578, w807418⟩, -, -, m, -⟩ := w910061
  obtain ⟨-, -, -, -, -, -, n1, w570428⟩ := num D le _ (m _ hy) _ (m _ hy)
  have pd : ∀ v, v ≠ 0 → 0 < w770535 D (w039537 ι y₀) v := fun v => (w915505 (m _ hy)).2.dotProduct_mulVec_pos
  have nn : ∀ v, 0 ≤ w770535 D (w039537 ι y₀) v := fun v => (w915505 (m _ hy)).2.posSemidef.dotProduct_mulVec_nonneg v
  choose u hu using fun i k => w648319 (w807418 i k)
  choose w hw using fun k => w648319 (Finset.dvd_prod_of_mem (fun i => (t i).den) (Finset.mem_univ k))
  have d0 : 0 < ∏ i, (t i).den := Finset.prod_pos fun i _ => (t i).pos
  generalize ∏ i, (t i).den = d at hw d0 ⊢
  have eT : w729349 (w684624 (of u *ᵥ w)) = (d * q : ℝ) • (w039537 ι y₀ + w343542 ι *ᵥ (w729349 t - y₀)) := by
    rw [mulVec_sub, show w039537 ι y₀ = w343542 ι *ᵥ y₀ from rfl, add_sub_cancel, w506176]
    refine funext fun i => (congrArg Rat.cast (show w684624 (of u *ᵥ w) i = d * q * (ι *ᵥ t) i from ?_)).trans (by simp [w729349])
    simp only [w684624, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, of_apply, ← hu, ← hw, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have w776711 : ∀ x : w295602 D.n ℤ, w729349 (w684624 x) ⬝ᵥ w825663 D.L ℝ *ᵥ w729349 (w684624 x) = (x ⬝ᵥ w825663 D.L ℤ *ᵥ x : ℤ) := fun x => by
    simp [w729349, w684624, w825663, mulVec, dotProduct]
  have w456038 := w776711 (ad D.L ℤ (of u *ᵥ w) *ᵥ a)
  rw [show w729349 (w684624 (ad D.L ℤ (of u *ᵥ w) *ᵥ a)) = ad D.L ℝ (w729349 (w684624 (of u *ᵥ w))) *ᵥ w729349 (w684624 a) from funext fun i =>
    (RingHom.map_mulVec ((Rat.castHom ℝ).comp (Int.castRingHom ℚ)) _ a i).trans (by rw [v654344]; rfl), eT, w758509, w512220, smul_mulVec, add_mulVec,
    mulVec_smul, smul_dotProduct, dotProduct_smul, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    w198395 (ad D.L ℝ (w343542 ι *ᵥ _) *ᵥ _) (ad D.L ℝ (w039537 ι y₀) *ᵥ _), smul_eq_mul, smul_eq_mul] at w456038
  have w314287 := pd (w729349 (w684624 a)) fun e => a0 (funext fun i => by simpa [w729349, w684624] using congrFun e i)
  have w475049 := w776711 a
  change 1 ≤ _ * w770535 D _ _
  generalize w729349 (w684624 a) = b at w456038 w475049 w314287 ⊢
  generalize w343542 ι *ᵥ (w729349 t - y₀) = v at w456038 ht
  generalize w039537 ι y₀ = y at *
  have f : w770535 D y b = -(b ⬝ᵥ w825663 D.L ℝ *ᵥ b) + 2 * ((ad D.L ℝ y *ᵥ b) ⬝ᵥ w825663 D.L ℝ *ᵥ ad D.L ℝ y *ᵥ b) := by
    rw [w519622, w770535, show D.w569409 y = -(w825663 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)) from rfl]
    simp only [neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_smul, dotProduct_neg,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have c1 : (1 : ℝ) ≤ c := by exact_mod_cast c0
  have w747348 := abs_le.1 (abs_le_of_sq_le_sq (b := w770535 D y b / 16) ((w570428 _ _).2.trans ((mul_le_mul ((w570428 y b).1.trans
    (mul_le_mul_of_nonneg_right n1 w314287.le)) (w570428 v b).1 (nn _) (by positivity)).trans (by nlinarith [mul_pos w314287 w314287]))) (by positivity))
  have w583709 := abs_le.1 ((abs_le_of_sq_le_sq ((w570428 _ _).2.trans_eq (sq _).symm) (nn _)).trans ((w570428 v b).1.trans
    (mul_le_mul_of_nonneg_right (show w770535 D y v ≤ 1 / 16 by nlinarith [nn v]) w314287.le)))
  have s0 : (0 : ℝ) < (d * q) ^ 2 := by positivity
  have z : (0 : ℝ) < (2 * ((ad D.L ℤ (of u *ᵥ w) *ᵥ a) ⬝ᵥ w825663 D.L ℤ *ᵥ ad D.L ℤ (of u *ᵥ w) *ᵥ a) - (d * q) ^ 2 * (a ⬝ᵥ w825663 D.L ℤ *ᵥ a) : ℤ) := by
    push_cast; rw [← w456038, ← w475049]; nlinarith
  have w617143 := (Int.cast_one_le_of_pos (R := ℝ) (Int.cast_pos.1 z))
  have l : ((d : ℝ) * q) ^ 2 ≤ (d * X) ^ 2 := by gcongr
  push_cast at w617143 ⊢
  rw [← w456038, ← w475049] at w617143
  nlinarith

end w581521.w926680.M

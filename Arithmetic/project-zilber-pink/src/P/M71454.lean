import P.M70442

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w765703
open Matrix NumberField Finset w314652
open w692049 (w962158)
open E (w870640)

theorem w225675 (l : w682678) {N : ℕ} (h : 0 < N) : ‖(N : ℚ_[l])‖ = ((l.1 : ℝ) ^ N.factorization l)⁻¹ := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 h.ne'), Padic.valuation_natCast, Nat.factorization_def _ l.2,
    _root_.zpow_neg, zpow_natCast]
theorem v596482 (l : w682678) : (1 : ℝ) < l.1 := Nat.one_lt_cast.2 l.2.one_lt
theorem w006661 {n : ℕ} {K : Type} [Field K] {v : Val K} {r s : ℝ} {g : GL (Fin n) K} (h : w488775 v r g) (l : r ≤ s) : w488775 v s g :=
  ⟨fun i j => (h.1 i j).trans l, fun i j => (h.2 i j).trans l⟩
theorem w183834 {n : ℕ} {K : Type} [Field K] {S : Set (w427199 n K)} {g : GL (Fin n) K} : g ∈ v888293 S ↔ ∀ a ∈ S, a * g.1 = g.1 * a :=
  ⟨fun h => h.1, fun h => ⟨h, fun a m => (Commute.units_inv_right (h a m)).eq⟩⟩
theorem w970344 {n N N' : ℕ} {α : w427199 n ℚ} (h : w962158 N α) (d : N ∣ N') (p : 0 < N') : w962158 N' α := by
  obtain ⟨k, rfl⟩ := d
  obtain ⟨-, a, A, B, hA, hB⟩ := h
  have : ∀ (A : w427199 n ℤ) (β : w427199 n ℚ), w692049.w277309 A = (N : ℚ) • β → w692049.w277309 (k • A) = ((N * k : ℕ) : ℚ) • β := fun A β e => by
    rw [Nat.cast_mul, mul_comm, mul_smul, ← e]; ext; simp only [w692049.w277309, map_apply, Matrix.smul_apply]; simp
  exact ⟨p, a, _, _, this A _ hA, this B _ hB⟩
theorem w489444 {a b : Type} {q q' : ℕ} {A : Matrix a b ℂ} (h : w789840 q A) (d : q ∣ q') : w789840 q' A := by
  obtain ⟨k, rfl⟩ := d
  intro i j
  have := (h i j).nsmul k
  simpa [mul_comm, mul_left_comm, mul_assoc] using this
theorem w994915 (m : w682678 → ℕ) {N : ℕ} (p : 0 < N) (h : ∀ l, l.1 ^ m l ∣ N) : ∃ M, M ∣ N ∧ ∀ l : w682678, M.factorization l = m l := by
  have k : ∀ a, (if h : a.Prime then m ⟨a, h⟩ else 0) ≤ N.factorization a := fun a => by
    split_ifs with e
    exacts [(e.pow_dvd_iff_le_factorization p.ne').1 (h ⟨a, e⟩), zero_le]
  let f : ℕ →₀ ℕ := Finsupp.onFinset N.factorization.support _ fun a e =>
    Finsupp.mem_support_iff.2 fun z => e (Nat.le_zero.1 (z ▸ k a))
  exact ⟨_, Nat.prod_pow_dvd_of_le_factorization (f := f) k, fun l => by
    rw [Nat.factorization_prod_pow_eq_self_of_le_factorization (f := f) k]; exact dif_pos l.2⟩
def mono {D D₁ : w063846} {F : w870640} {ε : w427199 D.n ℂ} {q q' : ℕ} (b : w708367 D D₁ F ε q) (d : q ∣ q') (p : 0 < q') : w708367 D D₁ F ε q' :=
  { b with
    w910061 := let ⟨a, _, ⟨c₁, c₂, c₃, c₄, w319233, c₆⟩, e, f⟩ := b.w910061
      ⟨a, p, ⟨c₁, c₂, c₃, c₄, w319233.trans (Nat.cast_le.2 (Nat.le_of_dvd p d)), c₆⟩, e.trans (Int.natCast_dvd_natCast.2 d), f⟩
    rat := ⟨b.rat.1, b.rat.2.1, w489444 b.rat.2.2.1 d, w489444 b.rat.2.2.2.1 d, b.rat.2.2.2.2⟩ }
theorem w210872 {n : ℕ} {U : w508236 n} (σ : ℂ ≃+* ℂ) {a : w295602 n ℂ} (h : a ∈ v015092 U) : σ ∘ a ∈ v015092 U :=
  L.w101330.2 fun φ => L.w101330.1 h (φ ∘ₗ σ.toAddMonoidHom.toRatLinearMap)
variable {D D' : w063846} {i : w231743 D D'} {c q : ℕ} {s : w329807 i c q}
theorem w481204 (τ : w445784 s) : ∀ l ∈ τ.𝓛, ∀ ρ, (τ.v l).v821721 ρ → w822690 i.F ρ (.refl ℂ) → w822690 s.L ρ (.refl ℂ) := by
  intro l m ρ w685942 w412269 z hz
  obtain ⟨a, a1, a0, -, a2, a3⟩ := (τ.pl l m).2.2.2.2.2.2.2.1
  have k := a3 ρ ((τ.v l).iso ρ w685942) (ext fun x y => w412269 _ (s.fl.2.2.1 x y).2) (ext fun x y => w412269 _ (s.fl.2.2.2.2.1 x y).2)
    fun x => ⟨fun h => by simpa [Function.comp_def] using w210872 ρ.symm h, w210872 ρ⟩
  obtain ⟨j, w010263⟩ := Function.ne_iff.1 a0
  obtain ⟨st, mem⟩ := s.w022064.1.w779923 c a a1 a2
  replace st : star (a j) = -a j := congrFun st j
  replace k : ρ (a j) = a j := congrFun k j
  have w965372 : star z ∈ s.L := (s.w022064.1.pt.2.2.2.2 starRingAut z hz).1
  have h1 : ρ (z + star z) = z + star z := w412269 _ (s.fl.2.1 _ (add_mem hz w965372) (by rw [star_add, star_star, add_comm]))
  have h2 : ρ ((z - star z) * a j) = (z - star z) * a j := w412269 _ (s.fl.2.1 _ (mul_mem (sub_mem hz w965372) (mem j)) (by
    rw [star_mul', st, star_sub, star_star]; ring))
  rw [map_mul, k, mul_left_inj' w010263, map_sub] at h2
  rw [map_add] at h1
  show ρ z = z
  linear_combination (h1 + h2) / 2

set_option maxHeartbeats 800000 in
theorem w240406 (w741213 : w339430) (w632206 : w868753) (w150603 : w794137) (la : w179579) (lb : w641812) (w702372 : w848034) (w179005 : w700140) (w628094 : w394847) (w159169 : w078328) : w541794 := by
  intro D D' c f
  by_cases w563522 : W.v699051 D
  swap
  · exact ⟨0, 0, fun _ _ => ⟨0, fun _ _ s => (w563522 s.hy.1).elim⟩⟩
  obtain ⟨w246440, w741213⟩ := w741213 D w563522 f
  obtain ⟨c₁, hc⟩ : ∃ x, x = w246440 + c + f + 2 := ⟨_, rfl⟩
  obtain ⟨w757551, w632206⟩ := w632206 c₁
  obtain ⟨Cb, w150603⟩ := w150603 c₁
  obtain ⟨a₁, la⟩ := la c₁
  obtain ⟨a₂, lb⟩ := lb c₁
  obtain ⟨a₃, w179005⟩ := w179005 c₁
  refine ⟨c₁, a₁ + a₂ + a₃, fun C hC => ?_⟩
  obtain ⟨x₁, la⟩ := la C (by omega)
  obtain ⟨x₂, lb⟩ := lb C (by omega)
  obtain ⟨x₃, w179005⟩ := w179005 C (by omega)
  obtain ⟨e₁, h₁⟩ : ∃ x, x = 1 + (2 * c₁).factorial + w246440 := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ x, x = x₁ + x₂ + 4 * C + 1 + (e₁ + (e₁ + 1 + 1) * Cb) * (w757551 + Cb + 1) := ⟨_, rfl⟩
  refine ⟨C', fun i q s τ hf => ?_⟩
  obtain ⟨w824006, _, w506766⟩ := s.fl.2.2.2.2.2.2
  obtain ⟨D₁, w477336, n1, hqb, ⟨b₀⟩⟩ := w741213 i.F s.ε s.fl.1 hf (fun x y => (s.fl.2.2.2.1 x y).2) s.w451517.1.fa.1 (fun z =>
    s.w451517.1.mu.2.2.2.1 (by rw [← s.w451517.1.fa.2.1, z, zero_mul, zero_mulVec])) s.w451517.1.fa.2.2.1 s.w451517.1.fa.2.2.2
  obtain ⟨q₀, hq₀⟩ : ∃ x, x = q * (2 * c₁).factorial * w477336 := ⟨_, rfl⟩
  have q0 : 0 < q₀ := hq₀ ▸ mul_pos (mul_pos s.w022064.1.pt.2.1 (Nat.factorial_pos _)) b₀.w910061.2.1
  have qq : q ∣ q₀ := hq₀ ▸ (dvd_mul_right _ _).mul_right _
  have b := mono b₀ (hq₀ ▸ dvd_mul_left _ _) q0
  obtain ⟨δ, w, t, δ₀, m, w930011, w585824, w816496, co, m0, hm, w080424, w182585, tb⟩ := w150603 D D' D₁ i c q q₀ s τ b qq (by omega) (by omega) (w481204 τ)
  replace w632206 := w632206 D D' D₁ i c q q₀ s τ b δ w δ₀ (hq₀ ▸ mul_dvd_mul_left _ (Int.natAbs_dvd_natAbs.2 b₀.w910061.2.2.2.1)) (by omega)
    w585824 w816496 co
  obtain ⟨q₁, hq₁⟩ : ∃ x, x = (q₀ * m) ^ (w757551 + Cb + 1) := ⟨_, rfl⟩
  have w087246 : 0 < q₁ := by rw [hq₁]; positivity
  have dq : ∀ k, k ≤ w757551 + Cb + 1 → q₀ ^ k ∣ q₁ := fun k h =>
    hq₁ ▸ (pow_dvd_pow_of_dvd (dvd_mul_right _ _) _).trans (pow_dvd_pow _ h)
  have d1 : q₀ ∣ q₁ := pow_one q₀ ▸ dq 1 (by omega)
  have nb : ∀ l : w682678, ‖((q₀ * m : ℕ) : ℚ_[l]) ^ Cb‖⁻¹ ≤ (l.1 : ℝ) ^ q₁.factorization l := fun l => by
    rw [← Nat.cast_pow, w225675 l (by positivity), inv_inv]
    exact pow_le_pow_right₀ (v596482 l).le ((Nat.factorization_le_iff_dvd (by positivity) w087246.ne').2
      (hq₁ ▸ pow_dvd_pow _ (by omega)) l)
  have pd : ∀ (l : w682678) x k, x ≤ k * q₁.factorization l → l.1 ^ x ∣ q₁ ^ k := fun l x k h => (pow_dvd_pow _ h).trans (by
    rw [pow_mul']; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) _)
  have om : ∀ l ∈ τ.𝓛, ¬ τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1 → τ.a l ≤ 2 * C * q₁.factorization l :=
    fun l m h => by_contra fun k => h (by
      obtain ⟨-, -, -, w575353, r1, -⟩ := τ.pl l m
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (v596482 l).le (by omega : _ ≤ 2 * τ.a l - 2 + 1)) w575353.le).trans_lt ?_
      rw [pow_succ, ← mul_assoc]
      exact mul_lt_of_lt_one_left (one_pos.trans (v596482 l)) r1)
  classical
  let τ' : w445784 s := { τ with
    𝓛 := τ.𝓛.filter fun l => τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1
    pl := fun l m => τ.pl l (mem_filter.1 m).1 }
  have w148793 : ∀ l : w682678, w733344 l t ∈ G D₁.L ℚ_[l] ⊓ v888293 {(w733344 l δ).1, (w733344 l w).1} := fun l => ⟨((w159169 D₁).1 t w182585.1.1).1 l, w183834.2 (by
    have k : ∀ a : w476069 D₁.n, a.1 ∈ ({δ.1, w.1} : Set _) → (w733344 l a).1 * (w733344 l t).1 = (w733344 l t).1 * (w733344 l a).1 := fun a h => by
      rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, show a * t = t * a from Units.ext (w183834.1 w182585.2 _ h)]
    rintro _ (rfl | rfl)
    exacts [k δ (Or.inl rfl), k w (Or.inr rfl)])⟩
  have key : ∀ l : w682678, ∃ (w344057 : w872068 D₁.n l) (K' P : _) (e : _) (x I J : ℕ), w856118 D₁.L K' P (w733344 l δ) (w733344 l w) w344057 e x I J ∧
      l.1 ^ x ∣ q₁ ^ C' * τ'.N ^ 2 ∧ (l.1 ∣ i.p * i.p' → x = 0) ∧ (l.1 = 3 → 0 < x) ∧ (¬ τ.B → w344057 = w733344 l t) ∧
      (l ∈ τ'.𝓛 → ∃ d : w449706 D₁.L l c₁ (τ.a l) (q₁.factorization l) τ.B (w733344 l δ) (w733344 l w) w344057, 0 < x ∧ K' = d.K' ∧ P = d.P C ∧
        e = d.e ∧ I * l.1 ^ τ.a l ≤ l.1 ^ (C' * q₁.factorization l) * J ∧
        b.w528174 (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x) ∧ (l ∉ τ'.𝓛 → (τ.B → w344057 = 1) ∧ K' = w513889 D₁.L l ∧
        P = w943703 D₁.L (w972854 l) (l.1 ^ (3 * x))⁻¹ ∧ e = 0 ∧ I = 1 ∧ J = 1) := fun l => by
    by_cases w222759 : l ∈ τ'.𝓛
    · have m' := (mem_filter.1 w222759).1
      have a0 := (τ.pl l m').2.1
      obtain ⟨-, t₀, d, -, w265582⟩ := w632206 l m' (q₁.factorization l) (by
        simpa using (Nat.factorization_le_iff_dvd (by positivity) w087246.ne').2 (dq w757551 (by omega)) l)
      have w269440 : ∀ x, x ≤ C' → l.1 ^ (2 * τ.a l + x * q₁.factorization l) ∣ q₁ ^ C' * τ'.N ^ 2 := fun x h => by
        rw [add_comm, pow_add, pow_mul' _ 2]
        exact mul_dvd_mul (pd l _ _ (Nat.mul_le_mul_right _ h)) (pow_dvd_pow_of_dvd (dvd_prod_of_mem _ w222759) 2)
      have up : ∀ x J, x ≤ C' → l.1 ^ (x * q₁.factorization l) * J ≤ l.1 ^ (C' * q₁.factorization l) * J := fun x J h =>
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right l.2.pos (Nat.mul_le_mul_right _ h))
      by_cases hB : τ.B
      · obtain ⟨I, J, lo, w130284⟩ := lb _ _ _ _ _ _ _ _ _ d hB
        exact ⟨_, _, _, _, _, I, J, lo, w269440 _ (by omega), fun h => ((τ.pl l m').1 h).elim, fun _ => by omega, fun h => (h hB).elim,
          fun _ => ⟨d, by omega, rfl, rfl, rfl, w130284.trans (up _ _ (by omega)), w265582⟩, fun h => (h w222759).elim⟩
      · let d' : w449706 D₁.L l c₁ (τ.a l) (q₁.factorization l) τ.B (w733344 l δ) (w733344 l w) (w733344 l t) := { d with
          w236842 := ⟨d.w236842.1, d.w236842.2.1, d.w236842.2.2.1, w006661 (((tb l).2.2 m').2 _ _ d w265582) (nb l)⟩
          tt := ⟨w148793 l, fun h => (hB h).elim, d.tt.2.2⟩ }
        obtain ⟨J, lo, w130284⟩ := la _ _ _ _ _ _ _ _ _ d' hB
        exact ⟨_, _, _, _, _, 1, J, lo, w269440 _ (by omega), fun h => ((τ.pl l m').1 h).elim, fun _ => by omega, fun _ => rfl,
          fun _ => ⟨d', by omega, rfl, rfl, rfl, (one_mul _).trans_le (w130284.trans (up _ _ (by omega))), w265582⟩, fun h => (h w222759).elim⟩
    obtain ⟨x, x1, w838305, w862646, w023185⟩ : ∃ x, x ≤ C' * q₁.factorization l ∧ (l.1 ∣ i.p * i.p' → x = 0) ∧ (l.1 = 3 → 0 < x) ∧
        w488775 (w972854 l) (l.1 ^ x) (w733344 l t) := by
      by_cases pp : l.1 ∣ i.p * i.p'
      · exact ⟨0, zero_le, fun _ => rfl, fun h => absurd (Nat.eq_one_of_dvd_coprimes s.hy.2.2.2.2.2.1 pp h.dvd) l.2.ne_one,
          (pow_zero (l.1 : ℝ)).symm ▸ (tb l).1 pp⟩
      refine ⟨_, le_rfl, fun h => (pp h).elim, fun h => mul_pos (by omega) (l.2.factorization_pos_of_dvd w087246.ne' (Dvd.dvd.trans (by
        rw [h, hq₀]; exact ((Nat.dvd_factorial three_pos (by omega)).mul_left _).mul_right _) d1)), ?_⟩
      have := Nat.mul_le_mul_right (q₁.factorization l) (by omega : 4 * C + 1 ≤ C')
      by_cases m' : l ∈ τ.𝓛
      · have := om l m' fun h => w222759 (mem_filter.2 ⟨m', h⟩)
        refine w006661 ((tb l).2.2 m').1 ((mul_le_mul_of_nonneg_right (nb l) (by positivity)).trans ?_)
        rw [← pow_add]
        exact pow_le_pow_right₀ (v596482 l).le (by linarith)
      · exact w006661 ((tb l).2.1 m') ((nb l).trans (pow_le_pow_right₀ (v596482 l).le (Nat.le_mul_of_pos_left _ (by omega))))
    by_cases hB : τ.B
    · exact ⟨1, _, _, 0, x, 1, 1, w702372 _ _ _ _ _ _ _ _ (one_mem _) (w006661 ⟨w770000, w770000⟩ (one_le_pow₀ (v596482 l).le)) w862646,
        (pd l _ _ x1).mul_right _, w838305, w862646, fun h => (h hB).elim, fun h => (w222759 h).elim, fun _ => ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨_, _, _, 0, x, 1, 1, w702372 _ _ _ _ _ _ _ _ (w148793 l) w023185 w862646, (pd l _ _ x1).mul_right _, w838305, w862646, fun _ => rfl,
        fun h => (w222759 h).elim, fun _ => ⟨fun h => (hB h).elim, rfl, rfl, rfl, rfl, rfl⟩⟩
  choose w344057 K' P e x I J w456038 w475049 w303567 w824431 w353047 w629055 w839076 using key
  choose d w629055 using w629055
  have w314287 : 0 < q₁ ^ C' * τ'.N ^ 2 := mul_pos (pow_pos w087246 _) (pow_pos (prod_pos fun l _ => pow_pos l.2.pos _) _)
  obtain ⟨M, w064955, M2⟩ := w994915 x w314287 w475049
  have M0 := Nat.pos_of_dvd_of_pos w064955 w314287
  have w558391 : ∀ l : w682678, l.1 ∣ M ↔ 0 < x l := fun l => by rw [l.2.dvd_iff_one_le_factorization M0.ne', M2]; rfl
  have w610521 : ∀ l : w682678, l ∈ M.primeFactors.subtype Nat.Prime ↔ l.1 ∣ M := fun l =>
    mem_subtype.trans ((Nat.mem_primeFactors_of_ne_zero M0.ne').trans (and_iff_right l.2))
  refine ⟨τ', q₁, ?_, ?_, ⟨⟨D₁, mono b d1 w087246, M, δ, w, ⟨K', P, w344057, e, I, J, _, ⟨b.w910061.1, M0, (w558391 ⟨3, Nat.prime_three⟩).2 (w824431 _ rfl), w610521⟩,
    fun l => (M2 l).symm ▸ w456038 l, ?_⟩, d, ⟨qq.trans d1, by omega, by omega, Nat.coprime_of_dvd fun k w794211 a b =>
      ((w558391 ⟨k, w794211⟩).1 a).ne' (w303567 _ b), w064955⟩, ⟨w930011, w585824, fun a h => ⟨(w080424 a h).1, w970344 (w080424 a h).2.1 (dq _ (by omega)) w087246, (w080424 a h).2.2⟩⟩,
    fun l m => let ⟨a, b, c, d, e, f⟩ := w629055 l m; ⟨(w610521 l).2 ((w558391 l).2 a), b, c, d, e, (mem_filter.1 m).2, f.on, f.off⟩,
    fun l m => (M2 l).symm ▸ (w839076 l m).2⟩⟩⟩
  · have w926680 : 2 ≤ q + 2 := by omega
    have h0 : q₀ ≤ (q + 2) ^ e₁     := by
      rw [hq₀, h₁, pow_add, pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by rw [pow_one]; omega) (w133489 w926680 _)) (hqb.trans (Nat.pow_le_pow_left (by omega) _))
    refine hq₁ ▸ (v049081 (a :=     e₁ + (e₁ + 1 + 1) * Cb) ?_ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    rw [pow_add]
    exact Nat.mul_le_mul h0 (hm.trans (v049081 (w379915 w926680 h0 (w926680.trans_eq (pow_one _).symm)) _))
  · rw [w445784.N, ← prod_filter_not_mul_prod_filter τ.𝓛 fun l => τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (pow_pos w087246 _) (w666935 _ _ fun l m => pd l _ _
      ((om l (mem_filter.1 m).1 (mem_filter.1 m).2).trans (Nat.mul_le_mul_right _ (by omega)))))
  · by_cases hB : τ.B
    · obtain ⟨a, a1, a2⟩ := w628094 D₁ b.w910061.1 τ'.𝓛 w344057 M M0 (fun l m => (w179005 _ _ _ _ _ _ _ _ _ (d l m) hB).1) fun l m => (w839076 l m).1 hB
      exact ⟨a, a1, fun l => (w456038 l).w499190.2.2.1 (by rw [← M2, ← w225675 l M0]; exact a2 l)⟩
    · exact ⟨t, w182585.1, fun l => by rw [w353047 l hB, inv_mul_cancel]; exact one_mem _⟩

end w581521.w608183.w765703

import P.M85428
import P.M76522

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888

namespace w662309

abbrev w057773 (r m : ℕ) (y : w667447 r) : v973332 (w049505 r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem w228957 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : w667447 r) :
    w569591 p K r m y = X (w057773 r m y) ^ p ^ m := by
  simp [w569591, w199037, w317477, w049505, w057773]

theorem w669396 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : w667447 r)
    (N : ℕ) :
    w569591 p K r m y ^ N = monomial (Finsupp.single (w057773 r m y) (p ^ m * N)) 1 := by
  rw [w228957, ← pow_mul, X_pow_eq_monomial]

theorem w001762 (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : w667447 r) (N : ℕ)
    (ω : w667447 r → ℝ) :
    v957260 p ω (Finsupp.single (w057773 r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [v957260, Finsupp.weight_single, nsmul_eq_mul]
  simp only [w269440, w049505]
  push_cast
  field_simp
  ring

end w662309

open w662309 in
theorem w476849 : w662309 := by
  intro p _ K _ r m y N Q R ω γ hQ hmem
  rw [w271546, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (w057773 r m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, w669396, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have w795580 : v957260 p ω (Finsupp.single (w057773 r m y) (p ^ m * N) + a) ≤ γ :=
      hmem (Finset.mem_coe.mpr hs)
  rw [w763942, w001762] at w795580
  show v957260 p ω a ≤ γ - N * ω y
  linarith

end w439130.w906888.w042895.w851393

end

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888
open w439130.w000119.w851393 (v224228)

namespace w633485

theorem w237516 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (w667447 r) (WittVector p K)) :
    w199037 p (w049505 r m) K (map (v224228 p K m) f) =
      (eval₂ (WittVector.map (C : K →+* v129527 K (w049505 r m))) (w317477 p (w049505 r m) K) f).coeff
          0 ^ p ^ m := by
  have : CharP (v129527 K (w049505 r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (v129527 K (w049505 r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (w199037 p (w049505 r m) K).toRingHom.comp (map (v224228 p K m)) =
      (iterateFrobenius (v129527 K (w049505 r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (WittVector.map (C : K →+* v129527 K (w049505 r m))) (w317477 p (w049505 r m) K))) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun y => ?_)
    · simp [v224228, iterateFrobenius_def, WittVector.constantCoeff_apply, WittVector.map_coeff,
        MvPolynomial.algebraMap_eq]
    · simp [w199037, iterateFrobenius_def, WittVector.constantCoeff_apply, w049505]
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      coe_eval₂Hom,
    iterateFrobenius_def, WittVector.constantCoeff_apply] at this
  exact this

theorem w001762 (p : ℕ) [Fact p.Prime] {ι : Type} (m : ℕ) (v : v973332 (fun _ : ι => m + 1))
    (w573381 : v.1.2 = 0) : v957260 p (1 : ι → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [v957260, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [w269440, nsmul_eq_mul, Nat.cast_pow, w573381, zero_add]
  field_simp
  ring

end w633485

open w633485 in
theorem w095574 : w633485 := by
  intro p _ K _ _ r m k ρ j hk
  let v : v973332 (fun _ : Fin 5 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : v129527 K (fun _ : Fin 5 => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have w795580 := w001762 p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (w910113 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact w795580.ge
  · refine (w606670 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [w795580]
    exact_mod_cast hk
  · rw [w237516]
    simp only [AlgHom.toLinearMap_apply, map_pow, w695311]
    rfl

end w439130.w906888.w042895.w851393

end

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888
open w439130.w000119 (w922033 w701306 w507319 w798814 w182598 v258190 w336478 w839360 w318563
  w579027 v124726)
open w439130.w000119.w851393 (w434807 w685179 w378666 w724118 w153624 w293803 v224228)

namespace w109747
open w748091

section Misc
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem w846341 (a : v174850 (w158898 2 (m + 1))) :
    v957260 p 1 a = (Finsupp.weight (w724118 p (w158898 2 (m + 1))) a : ℝ) / p ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, w724118, w269440, Pi.one_apply, one_mul,
      smul_eq_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [w158898]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
  ring

theorem w491473 {P : v129527 K (w158898 2 (m + 1))} {N₀ : ℕ}
    (hP : P.IsWeightedHomogeneous (w724118 p (w158898 2 (m + 1))) N₀) :
    P ∈ w271546 p _ K 1 ((N₀ : ℝ) / p ^ m) ∧
      ∀ D : ℕ, P ≠ 0 → P ∈ w271546 p _ K 1 (D : ℝ) → N₀ ≤ p ^ m * D := by
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have w795580 : ∀ a ∈ P.support, v957260 p 1 a = (N₀ : ℝ) / p ^ m := fun a ha => by
    rw [w846341, hP (mem_support_iff.1 ha)]
  refine ⟨w606670.2 fun a ha => (w795580 a ha).le, fun D w713276 hD => ?_⟩
  obtain ⟨a, ha⟩ : P.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.2 fun h => w713276 (support_eq_empty.1 h)
  have h := w606670.1 hD a ha
  rw [w795580 a ha, div_le_iff₀ hp0] at h
  exact_mod_cast (by linarith : (N₀ : ℝ) ≤ (p : ℝ) ^ m * D)

theorem w363777 (ω : w667447 r → ℝ) (y : w667447 r) :
    w569591 p K r m y ∈ w271546 p (w049505 r m) K ω (ω y) := by
  have h := w662309.w669396 p K r m y 1
  rw [pow_one] at h
  rw [h]
  refine w606670.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), w662309.w001762]
  simp

theorem w917710 {q : ℕ} {τ : w667447 r → ℝ} {h : MvPolynomial (Fin 2) K} {n : ℕ}
    (hh : h.IsHomogeneous n) :
    w199037 p (w049505 r m) K (aeval ![X w667447.w136368, X w667447.v198511] h) ∈
      w271546 p (w049505 r m) K τ (n * w191924 q r τ) := by
  rw [h.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hw : d 0 + d 1 = n := by
    have := hh (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [aeval_monomial, map_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    AlgHom.commutes, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  refine w579604 (w294710 (w539713 (w363777 τ w667447.w136368) (d 0))
    (w539713 (w363777 τ w667447.v198511) (d 1))) ?_
  rw [← hw]
  push_cast
  nlinarith [w582062 (q := q) (τ := τ), w728671 (q := q) (τ := τ),
    (Nat.cast_nonneg (d 0) : (0 : ℝ) ≤ d 0), (Nat.cast_nonneg (d 1) : (0 : ℝ) ≤ d 1)]

theorem w923491 {I : Submodule K (v129527 K (w049505 r m))} {a b : ℝ} {x H : v129527 K (w049505 r m)}
    (hx : x ∈ I * w271546 p (w049505 r m) K 1 a) (hH : H ∈ w271546 p (w049505 r m) K 1 b) :
    H * x ∈ I * w271546 p (w049505 r m) K 1 (a + b) := by
  refine Submodule.mul_induction_on hx (fun i hi n hn => ?_) (fun x y hx hy => ?_)
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [add_comm]; exact w294710 hH hn)
  · rw [mul_add]
    exact add_mem hx hy

end Misc

section w626514

theorem w834614 {q s l m : ℕ} (hl : 5 * s + 2 ≤ l) : q * w839360 s l m ≤ w701306 q s l m := by
  unfold w839360 v258190 w701306 w182598 w798814
  have h : 2 * (l + s) ≤ 4 * (l - (2 * s + 1)) := by omega
  calc q * ((m + 1) * (2 * w355979 m * (l + s))) = q * (m + 1) * w355979 m * (2 * (l + s)) := by ring
    _ ≤ q * (m + 1) * w355979 m * (4 * (l - (2 * s + 1))) := Nat.mul_le_mul_left _ h
    _ = 4 * q * (m + 1) * (w355979 m * (l - (2 * s + 1))) := by ring

theorem w306250 {r s l m : ℕ} (hr : 2 ≤ r) (hl : 5 * s + 2 ≤ l) :
    (w507319 r s l m : ℝ) ≤
      ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * l - s * r) - (r + m + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  have h1 : (s + 1) * (r + 2) ≤ (r + 2 - 1) * l := by
    rw [show r + 2 - 1 = r + 1 by omega]
    nlinarith
  unfold w507319 w355979
  rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_mul, show r + 2 - 1 = r + 1 by omega]
  push_cast
  have key : (r : ℝ) + 2 + m + 1 ≤ 8 * ((m : ℝ) + 1) ^ 2 * ((r : ℝ) + 2) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
      sq_nonneg (m : ℝ), mul_nonneg (sq_nonneg (m : ℝ)) (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
      (Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  linarith [key]

theorem w047085 {q r : ℕ} (hq : 1 ≤ q) : w191924 q r 1 ≤ r + 1 := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  unfold w191924
  simp only [Pi.one_apply, mul_one]
  refine max_le (by linarith) (max_le (by linarith) ?_)
  exact div_le_self (by linarith) hq'

theorem w338420 {q r s l m κ : ℕ} (hr : 2 ≤ r) :
    3 * q * (r + 1) * (w839360 s l m + w701306 q s l m) ≤ w153624 q r s l m κ := by
  unfold w153624
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 48 * (r + 1) ≤ 100 * r ^ 4 := by nlinarith [pow_le_pow_left₀ (Nat.zero_le 2) hr 3]
  unfold w336478
  have hle : w839360 s l m + w701306 q s l m ≤
      w182598 q m + w839360 s l m + w701306 q s l m + w318563 1 q s l m κ (1 + 1) := by omega
  calc 3 * q * (r + 1) * (w839360 s l m + w701306 q s l m) * 16
      = q * (48 * (r + 1)) * (w839360 s l m + w701306 q s l m) := by ring
    _ ≤ q * (100 * r ^ 4) * (w182598 q m + w839360 s l m + w701306 q s l m + w318563 1 q s l m κ
        (1 + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) hle
    _ = 100 * 1 * q * r ^ 4 * (w182598 q m + w839360 s l m + w701306 q s l m + w318563 1 q s l m κ
        (1 + 1)) := by
      ring

end w626514

section w371620

theorem w754256 {q r s l m κ : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    (((m + 1) * ((q : ℝ) - 1) + 1) * w191924 q r 1 + m * (((q : ℝ) - 1) * w191924 q r 1) +
        (m + 1) * q) *
          (v258190 s l m : ℝ) +
        ((w701306 q s l m - (q - 1) * w839360 s l m : ℕ) : ℝ) * w191924 q r 1 ≤
            w153624 q r s l m κ ∧
      (w701306 q s l m + v258190 s l m : ℝ) * w191924 q r 1 ≤ w153624 q r s l m κ := by
  have hχ : w191924 q r 1 ≤ r + 1 := w047085 hq
  have w549795 : 0 ≤ w191924 q r 1 := w841009 fun _ => zero_le_one
  have hcap : ((3 * q * (r + 1) * (w839360 s l m + w701306 q s l m) : ℕ) : ℝ) ≤
      w153624 q r s l m κ := by
    exact_mod_cast w338420 hr
  have hK : ((w701306 q s l m - (q - 1) * w839360 s l m : ℕ) : ℝ) ≤ w701306 q s l m := by
    exact_mod_cast Nat.sub_le _ _
  have hC : (w839360 s l m : ℝ) = (m + 1) * v258190 s l m := by
    unfold w839360
    push_cast
    ring
  push_cast at hcap
  rw [hC] at hcap
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hD0 : (0 : ℝ) ≤ v258190 s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ w701306 q s l m := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hX : (0 : ℝ) ≤ (m + 1) * q * (r + 1) := by positivity
  have e1 : ((m + 1) * ((q : ℝ) - 1) + 1) * w191924 q r 1 ≤ (m + 1) * q * (r + 1) := by
    have h : (m + 1) * ((q : ℝ) - 1) + 1 ≤ (m + 1) * q := by nlinarith
    calc _ ≤ ((m + 1) * q) * w191924 q r 1 := mul_le_mul_of_nonneg_right h w549795
      _ ≤ (m + 1) * q * (r + 1) := mul_le_mul_of_nonneg_left hχ (by positivity)
  have e2 : m * (((q : ℝ) - 1) * w191924 q r 1) ≤ (m + 1) * q * (r + 1) := by
    have h : ((q : ℝ) - 1) * w191924 q r 1 ≤ q * (r + 1) := by nlinarith
    nlinarith
  have w694113 : ((m : ℝ) + 1) * q ≤ (m + 1) * q * (r + 1) := by nlinarith
  have w033666 : ((w701306 q s l m - (q - 1) * w839360 s l m : ℕ) : ℝ) * w191924 q r 1 ≤
      w701306 q s l m * (r + 1) :=
    mul_le_mul hK hχ w549795 hK0
  constructor
  · calc _ ≤ (3 * ((m + 1) * q * (r + 1))) * (v258190 s l m : ℝ) + w701306 q s l m * (r + 1) :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) hD0) w033666
      _ ≤ 3 * q * (r + 1) * ((m + 1) * v258190 s l m + w701306 q s l m) := by
          nlinarith [mul_nonneg (mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ r + 1))
              (by linarith : (0 : ℝ) ≤ 3 * q - 1)]
      _ ≤ w153624 q r s l m κ := hcap
  · calc (w701306 q s l m + v258190 s l m : ℝ) * w191924 q r 1 ≤
          (w701306 q s l m + v258190 s l m) * (r + 1) :=
          mul_le_mul_of_nonneg_left hχ (by positivity)
      _ ≤ 3 * q * (r + 1) * ((m + 1) * v258190 s l m + w701306 q s l m) := by
          nlinarith [mul_nonneg (mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ r + 1))
              (by linarith : (0 : ℝ) ≤ 3 * q - 1),
            mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1)) hm0,
            mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1))
                (by linarith : (0 : ℝ) ≤ 3 * q - 1),
            mul_nonneg (mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1)) hm0)
              (by linarith : (0 : ℝ) ≤ 3 * q - 1)]
      _ ≤ w153624 q r s l m κ := hcap

theorem w490000 {q r s l m κ k : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r)
    (hk : w336478 1 q r s l m κ ≤ k) :
    v258190 s l m ≤ k := by
  have h1 := w338420 (q := q) (s := s) (l := l) (m := m) (κ := κ) hr
  have h2 : w153624 q r s l m κ ≤ w336478 1 q r s l m κ := Nat.div_le_self _ _
  have h3 : v258190 s l m ≤ w839360 s l m := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  have h4 : w839360 s l m + w701306 q s l m ≤ 3 * q * (r + 1) * (w839360 s l m + w701306 q s l m) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  omega

end w371620

end w109747

open w109747 w748091 in
theorem w517309 : w109747 := by
  intro hInv hW hRoot w285542 w192164 w045340 w887421 q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀
      hn₀ hM P N₀
    hP hhom
  classical
  by_cases hP0 : P = 0
  · refine ⟨0, ?_, zero_mem _, fun τ _ => zero_mem _⟩
    simp [hP0]
  have hPdeg : P ∈ w271546 p _ K 1 ((v258190 s l m : ℕ) : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + s))) = ((v258190 s l m : ℕ) : ℝ) := by
      unfold v258190 w355979
      push_cast
      ring
    rwa [he] at h
  have hframe : ∀ v, P ∈ w579027 p K m (θ v) r
      (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * l - s * r)) := by
    intro v
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h v r (by omega) (by nlinarith)
  obtain ⟨w106157, w883164⟩ := w491473 hhom
  have hN : N₀ ≤ p ^ m * v258190 s l m := w883164 _ hP0 hPdeg
  obtain ⟨c', hc'⟩ : ∃ c' : WittVector p K, c' * s₀ ^ r = 1 :=
    ⟨(↑hs₀.unit⁻¹ : WittVector p K) ^ r, by rw [← mul_pow, IsUnit.val_inv_mul, one_pow]⟩
  obtain ⟨Y, hY⟩ : ∃ Y : WittVector p (v129527 K (w049505 r m)),
      Y = WittVector.map C c' * w317477 p (w049505 r m) K w667447.beta ^ r * w317477 p
          (w049505 r m) K w667447.v537254 := ⟨_, rfl⟩
  have w651264 : ∀ τ : w667447 r → ℝ, (∀ x, 0 ≤ τ x) → w366165 p K r m τ (q * w191924 q r τ) Y :=
      fun τ hτ => by
    rw [hY]
    exact w855405 hW hτ hq c'
  have hsplit : w151515 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C c' * w479220 p K r m
          (w673526 p K r (w182598 q m) g₀ θ s₀ n₀ M) 0 + Y := by
    have h1 : WittVector.map (C : K →+* v129527 K (w049505 r m)) c' * WittVector.map C s₀ ^ r = 1 := by
      rw [← map_pow, ← map_mul, hc', map_one]
    rw [w578755, hY]
    linear_combination (-w151515 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) * h1
  choose w hw1 w503105 w466624 using fun v => w003493 (r := r) (m := m) hInv
      (w207692 p K r m g₀ θ v)
  have w370486 : ∀ v, w207692 p K r m g₀ θ v ∈ w495699 p K r m := fun v =>
    Subring.mul_mem _ (w501549 g₀) (Subring.prod_mem _ fun u _ => Subring.sub_mem _
      (w566695 (by simp)) (Subring.mul_mem _ (w501549 _) (w566695 (by simp))))
  have w157548 : ∀ v, ∃ R, w293803 p K m P
      ![WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) * w317477 p
          (w049505 r m) K w667447.w136368,
        WittVector.map C (θ v) * (WittVector.teichmuller p
            ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          w317477 p (w049505 r m) K w667447.w136368) + Y * w v]
      ![0, WittVector.map C c' * w479220 p K r m
          (w673526 p K r (w182598 q m) g₀ θ s₀ n₀ M) 0 * w v] =
        w569591 p K r m w667447.beta ^ w507319 r s l m * R := by
    intro v
    have w638798 : Y * w v = w317477 p (w049505 r m) K w667447.beta ^ r *
        (WittVector.map C c' * w317477 p (w049505 r m) K w667447.v537254 * w v) := by
      rw [hY]
      ring
    rw [w638798]
    have hc : (w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        supported K {x : v973332 (w049505 r m) | x ≠ w960217 r m} :=
      Subalgebra.pow_mem _ (w250939.1 (w370486 v) 0) _
    have hL := Subring.mul_mem _ (w795616 hc)
        (w566695 (p := p) (K := K) (r := r) (m := m)
      (l := w667447.w136368) (by simp))
    have hU := Subring.mul_mem _ (Subring.mul_mem _ (w501549 c')
        (w566695 (p := p) (K := K)
      (r := r) (m := m) (l := w667447.v537254) (by simp))) (w466624 v (w370486 v))
    exact w285542 p K r m (θ v) r _ P w667447.beta _ _ _ (w507319 r s l m) (hframe v) (w306250 hr hl)
      fun j _ => ⟨w551056 hL j, w551056 hU j⟩
  choose R hR using w157548
  have w094685 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have w914978 : ∀ τ : w667447 r → ℝ, (∀ x, 0 ≤ τ x) → ∀ v,
      ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * v258190 s l m - N₀) * R v ∈
        w271546 p (w049505 r m) K τ ((((q : ℝ) - 1) *
                ((m + 1) * (v258190 s l m : ℝ)) + v258190 s l m) *
          w191924 q r τ - w507319 r s l m * τ w667447.beta) := by
    intro τ hτ v
    have hy := w160343 (m := m) hW hτ hq g₀ θ v
    have w795580 := w002869 hW w192164 hτ hq (θ v) hy
      (w503105 v τ _ (mul_nonneg w094685 (w841009 hτ)) hτ hy)
      (w651264 τ hτ) (w638767 hW hτ hq (w182598 q m) c' g₀ θ s₀ n₀ M)
      P N₀ (v258190 s l m) w106157 hN
    refine w045340 p K r m w667447.beta (w507319 r s l m) _ _ τ _ ?_ w795580
    rw [hR v]
    ring
  have hg' : v224228 p K m g₀ ≠ 0 := (hg₀.map (v224228 p K m)).ne_zero
  have w425588 : Function.Injective fun v => v224228 p K m (θ v) :=
      fun a b h => hθ (iterateFrobenius_inj K p m h)
  obtain ⟨hh, w502788, hsum⟩ := w887421 K q (w839360 s l m) (w701306 q s l m) (v224228 p K m g₀)
    (fun v => v224228 p K m (θ v)) hq hg' w425588 (w834614 hl) (X 0 ^ w701306 q s l m)
        (isHomogeneous_X_pow _ _)
  have w640775 : w569591 p K r m w667447.w136368 ^ w701306 q s l m = ∑ v, w199037 p (w049505 r m) K
      (aeval ![X w667447.w136368, X w667447.v198511] (hh v)) *
        (w207692 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * v258190 s l m)) := by
    have h := congrArg (fun f => w199037 p (w049505 r m) K
        (aeval ![X w667447.w136368, X w667447.v198511] f)) hsum
    simp only [map_pow, map_sum, map_mul, aeval_X, Matrix.cons_val_zero, w309837] at h
    rw [w569591, h]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← pow_mul, w839360]
  obtain ⟨w446516, w475648⟩ := w754256 (s := s) (l := l) (m := m) (κ := κ) hq hr
  have hKC : (q - 1) * w839360 s l m ≤ w701306 q s l m :=
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (w834614 hl)
  have w427766 : ((w701306 q s l m - (q - 1) * w839360 s l m : ℕ) : ℝ) =
      w701306 q s l m - ((q : ℝ) - 1) * ((m + 1) * v258190 s l m) := by
    rw [Nat.cast_sub hKC, Nat.cast_mul, Nat.cast_sub hq]
    unfold w839360
    push_cast
    ring
  have w755532 : ∀ τ : w667447 r → ℝ, (∀ x, 0 ≤ τ x) →
      ∑ v, w199037 p (w049505 r m) K (aeval ![X w667447.w136368, X w667447.v198511] (hh v)) *
          (((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * v258190 s l
              m - N₀) * R v) ∈
        w271546 p (w049505 r m) K τ ((w701306 q s l m + v258190 s l m) * w191924 q r τ -
          w507319 r s l m * τ w667447.beta) := by
    intro τ hτ
    refine Submodule.sum_mem _ fun v _ =>
        w579604 (w294710 (w917710 (q := q) (w502788 v)) (w914978 τ hτ v)) ?_
    rw [w427766]
    nlinarith
  refine ⟨_, ?_, w579604 (w755532 1 fun _ => zero_le_one) ?_, w755532⟩
  · rw [w640775, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun v _ => ?_
    have hτ1 : ∀ l : w667447 r, (0 : ℝ) ≤ (1 : w667447 r → ℝ) l := fun _ => zero_le_one
    have hy := w160343 (m := m) hW hτ1 hq g₀ θ v
    have hw := w503105 v 1 _ (mul_nonneg w094685 (w841009 hτ1)) hτ1 hy
    obtain ⟨-, hL, hx1, -⟩ := w651919 hW hτ1 hq (θ v) hy hw (w651264 1 hτ1)
      (w638767 hW hτ1 hq (w182598 q m) c' g₀ θ s₀ n₀ M)
    have h1 := hRoot p K r m k q g₀ θ v (w673526 p K r (w182598 q m) g₀ θ s₀ n₀ M) 0 c' Y
        (w v) P N₀
      (v258190 s l m) _ _ (hw1 v) hsplit hhom hN (by exact_mod_cast w490000 hq hr hk)
      (mul_nonneg (by nlinarith) (w841009 hτ1)) (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg w094685 (w841009 hτ1))) hL hx1 hw
    have h2 := w923491 h1 (w917710 (q := q) (τ := 1) (w502788 v))
    have h3 : w199037 p (w049505 r m) K (aeval ![X w667447.w136368, X w667447.v198511] (hh v)) *
        (w207692 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * v258190 s l m)) *
          ev K (w158898 2 (m + 1)) (w454515 p K r m) P -
        w569591 p K r m w667447.beta ^ w507319 r s l m *
          (w199037 p (w049505 r m) K (aeval ![X w667447.w136368, X w667447.v198511] (hh v)) *
            (((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * v258190 s l
                m - N₀) * R v)) =
        w199037 p (w049505 r m) K (aeval ![X w667447.w136368, X w667447.v198511] (hh v)) *
          ((w207692 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * v258190 s l m)) *
            ev K (w158898 2 (m + 1)) (w454515 p K r m) P -
          ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * v258190 s l m - N₀) *
            w293803 p K m P
              ![WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                  w317477 p (w049505 r m) K w667447.w136368,
                WittVector.map C (θ v) *
                    (WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                  w317477 p (w049505 r m) K w667447.w136368) + Y * w v]
              ![0, WittVector.map C c' * w479220 p K r m
                  (w673526 p K r (w182598 q m) g₀ θ s₀ n₀ M) 0 *
                w v]) := by
      rw [hR v]
      ring
    rw [h3]
    refine SetLike.le_def.1 (mul_le_mul' le_rfl ?_) h2
    exact fun x hx => w579604 hx w446516
  · simp only [Pi.one_apply, mul_one]
    have : (0 : ℝ) ≤ w507319 r s l m := Nat.cast_nonneg _
    linarith

end w439130.w906888.w042895.w851393

end

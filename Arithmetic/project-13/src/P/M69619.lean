import P.M85428
import P.M68218
import P.M14092
import P.M93338
import P.M78305
import P.M15284

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888 w439130.w906888.w042895
open w439130.w000119 (w895243 w701306 w507319 v258190 w798814 w182598 w336478 w911179)
open w439130.w000119.w851393 (w153624)
open w439130.w000119.w851393.w167634 (w282860 w398150 w579604 w786542
  w444601 w562369)

private theorem w966769 (q r s l m κ : ℕ) (τ : w667447 r → ℝ) :
    w911179 1 q r s l m κ (τ ∘ w599952 r) 0 =
      (w701306 q s l m + v258190 s l m) * w191924 q r τ - w507319 r s l m * τ w667447.beta := by
  simp only [w911179, w439130.w000119.w191924, w191924, Function.comp_apply, Nat.cast_one,
      one_mul]
  rfl

theorem w079199 : w996287 := by
  intro w668883 w705414 w593669 w395051 w313416 q s l m κ r k hq hr hl hk p _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ
      hh hδ w640775 τ hτ
  obtain ⟨-, hS2, -⟩ := w562369 (d := 1) (s := s) (l := l) (m := m) (κ := κ) le_rfl hq hr
  obtain ⟨n, w300491, A, h1, h2⟩ := w313416 w668883 w705414 w593669 w395051 q s l m κ r k hq hr hl hk p
      (w080701.w702044 p) g₀ θ s₀ n₀ M
    hg₀ hθ hs₀ hn₀ hM h δ hh hδ w640775
  have hc : 16 * w153624 q r s l m κ ≤ w336478 1 q r s l m κ := by unfold w153624; omega
  have w960916 : (4 * w153624 q r s l m κ : ℝ) ≤ k := by
    exact_mod_cast (show 4 * w153624 q r s l m κ ≤ k by omega)
  have hN : (2 * w153624 q r s l m κ : ℝ) + w507319 r s l m + κ ≤
      ((w336478 1 q r s l m κ / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * w153624 q r s l m κ + w507319 r s l m + κ ≤
        w336478 1 q r s l m κ / 2 by omega)
  have w462405 : ∀ j, w300491 j ∈ w763659 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 := fun j => by
    obtain ⟨-, hd, w060693, hlead⟩ := h2 j
    refine w444601 (j := 0) (γ := w911179 1 q r s l m κ (τ ∘ w599952 r))
      (w282860 hd (by linarith)) ?_ fun _ => w398150 le_sup_left (w579604 w960916) hlead
    rw [w966769]
    exact w060693 τ hτ
  have hy : w199037 p (w049505 r m) (w080701.w702044 p) (X w667447.w136368 ^ w701306 q s l m *
        aeval ![X w667447.w136368, X w667447.v198511] h) =
      w569591 p (w080701.w702044 p) r m w667447.w136368 ^ w701306 q s l m *
        w199037 p (w049505 r m) (w080701.w702044 p) (aeval ![X w667447.w136368, X w667447.v198511] h) := by
    rw [map_mul, map_pow]; rfl
  rw [hy, ← sub_add_cancel (_ * _)
    (∑ j, w569591 p (w080701.w702044 p) r m w667447.beta ^ w507319 r s l m * w300491 j * A j)]
  refine add_mem (w398150 le_sup_right (w579604 (by linarith)) h1)
      (Submodule.sum_mem _ fun j _ => ?_)
  rw [show w569591 p (w080701.w702044 p) r m w667447.beta ^ w507319 r s l m * w300491 j * A j =
    w300491 j * (w569591 p (w080701.w702044 p) r m w667447.beta ^ w507319 r s l m * A j) by ring]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_left (w462405 j))
    (w282860 (w294710 (w539713 (w786542 m w667447.beta) _) (h2 j).1) ?_)
  simp only [mul_one]
  linarith

end w439130.w906888.w042895.w851393

end

noncomputable section
namespace w439130.w906888.w042895.w851393
open MvPolynomial w439130.w906888.w042895

namespace w143476

theorem w138253 {σ τ ι K : Type} [Field K] (f : σ → τ) (g : ι → MvPolynomial σ K)
    (h : MvPolynomial ι K) : rename f (aeval g h) = aeval (fun i => rename f (g i)) h := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, algebraMap_eq, rename_C, algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]

theorem w935287 (r : ℕ) : w599952 r w000119.w667447.w136368 = w667447.w136368 := rfl

theorem w397865 (r : ℕ) : w599952 r w000119.w667447.v198511 = w667447.v198511 := rfl

theorem w929807 (r : ℕ) : w599952 r w000119.w667447.w073645 = w667447.w073645 := rfl

theorem w410527 (r : ℕ) : w599952 r w000119.w667447.w214677 = w667447.w214677 := rfl

end w143476

open w143476 in
theorem w560817 : w143476 := by
  intro K _ r h δ G c h0 hh hc
  obtain ⟨Q₁, Q₂, Q₃, h₁, h₂, h₃, hQ⟩ :=
    w439130.w000119.w851393.w203486 K 1 r (fun _ => h) (fun _ => δ) G c 0 h0 hh hc
  refine ⟨rename (fun y => w599952 r y.1) Q₁, rename (fun y => w599952 r y.1) Q₂,
    rename (fun y => w599952 r y.1) Q₃, (totalDegree_rename_le _ _).trans h₁,
    (totalDegree_rename_le _ _).trans h₂, (totalDegree_rename_le _ _).trans h₃, ?_⟩
  have hR := congrArg (rename (fun y : w000119.w667447 r × Fin 1 => w599952 r y.1)) hQ
  simp only [w439130.w000119.w851393.w368838, w439130.w000119.w851393.w058155, map_add, map_mul, map_sub,
      map_pow,
    rename_X, rename_C, w138253, w935287, w397865, w929807,
    w410527] at hR
  have w573381 : (fun i => rename (fun y : w000119.w667447 r × Fin 1 => w599952 r y.1)
      (![X (w000119.w667447.w136368, 0), X (w000119.w667447.v198511, 0)] i)) =
      ![(X w667447.w136368 : MvPolynomial (w667447 r) K), X w667447.v198511] := by
    funext i
    fin_cases i <;> simp [w935287, w397865]
  rw [w573381] at hR
  exact hR

end w439130.w906888.w042895.w851393

end

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888 w439130.w906888.w042895
open w439130.w000119 (w701306 w336478 w318563 w649541 w182598)
open w439130.w000119.w851393 (v224228)

namespace w592909

theorem w059951 {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K]
    (f : MvPolynomial (w667447 r) K) {n : ℕ}
    (hf : f.totalDegree ≤ n) : w199037 p (w049505 r m) K f ∈ w271546 p (w049505 r m) K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine w606670.2 fun b hb => ?_
  rw [w423200.1 (w952297 (p := p) (fun _ => Nat.succ_pos m)
      (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem w105720 {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K]
    {S : Submodule K (v129527 K (w049505 r m))}
    {x f : MvPolynomial (w667447 r) K} {n : ℕ} (hx : w199037 p (w049505 r m) K x ∈ S)
    (hf : f.totalDegree ≤ n) :
    w199037 p (w049505 r m) K (x * f) ∈ S * w271546 p (w049505 r m) K 1 (n : ℝ) := by
  rw [map_mul]
  exact Submodule.mul_mem_mul hx (w059951 f hf)

theorem w259937 {σ K : Type} [Field K] {x y : MvPolynomial σ K} {m n : ℕ}
    (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)

theorem w562369 (q s l m κ r : ℕ) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    w752526 q s l m κ 1 = 8 * w649541 q s l m κ ∧ 24 * w649541 q s l m κ ≤
        w336478 1 q r s l m κ / 2 := by
  refine ⟨by simp [w752526, w318563], ?_⟩
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  unfold w336478
  simp only [w318563]
  set T := w182598 q m + w000119.w839360 s l m + w701306 q s l m
  set S := w649541 q s l m κ
  calc 24 * S * 2 ≤ 1 * (100 * (T + 64 * S)) := by omega
    _ ≤ q * r ^ 4 * (100 * (T + 64 * S)) := Nat.mul_le_mul_right _ hqr
    _ = _ := by ring

end w592909

open w592909 in
theorem w574718 : w592909 := by
  intro w831082 w262360 q s l m κ r k hq hr hk p _ _ g₀ θ s₀ n₀ M hM h δ h0 hh hδ
  obtain ⟨hG, hN⟩ := w562369 q s l m κ r hq hr
  set w702044 := w080701.w702044 p
  set w656684 := w701306 q s l m with w745873
  set B := w649541 q s l m κ with hB
  set G := w752526 q s l m κ 1
  set N := w336478 1 q r s l m κ / 2
  set c := v224228 p w702044 m M
  have hc : c ≠ 0 := (hM.map (v224228 p w702044 m)).ne_zero
  obtain ⟨Q₁, Q₂, Q₃, h1, h2, h3, hE⟩ := w262360 w702044 r h δ G c h0 hh hc
  set a := (X w667447.w136368 : MvPolynomial (w667447 r) w702044)
  set u := (C c⁻¹ ^ G : MvPolynomial (w667447 r) w702044) with hu
  have hu1 : u * C c ^ G = 1 := by
    rw [hu, ← mul_pow, ← C_mul, inv_mul_cancel₀ hc, C_1, one_pow]
  have key : a ^ (w656684 + δ) = a ^ w656684 * aeval ![a, X w667447.v198511] h * (u * Q₁) + a ^ G *
      (u * a ^ w656684 * Q₂) +
      (X w667447.w073645 * a + X w667447.w214677 * X w667447.v198511 - C c) * (u * a ^ w656684 * Q₃) := by
    rw [pow_add]
    linear_combination (u * a ^ w656684) * hE - (a ^ δ * a ^ w656684) * hu1
  have hB1 : w656684 + κ + 1 ≤ B := by rw [w745873, hB, w649541]
  have w578897 : 1 ≤ k := by omega
  have w358853 : w199037 p (w049505 r m) w702044 (X w667447.w073645 * a + X w667447.w214677 * X
      w667447.v198511 - C c) ∈
      w635708 p w702044 r m k (w673526 p w702044 r (w182598 q m) g₀ θ s₀ n₀ M) := by
    have e : (X w667447.w073645 * a + X w667447.w214677 * X w667447.v198511 - C c :
        MvPolynomial (w667447 r) w702044) =
        map (v224228 p w702044 m) (w673526 p w702044 r (w182598 q m) g₀ θ s₀ n₀ M 4) := by
      simp [a, c, w673526, w597723]
    rw [e]
    exact w831082 p w702044 r m k _ 4 w578897
  have hu0 : u.totalDegree ≤ 0 := by rw [hu, ← map_pow, totalDegree_C]
  have haK : (a ^ w656684).totalDegree ≤ w656684 := (totalDegree_X_pow _ _).le
  rw [key, map_add, map_add]
  refine add_mem (add_mem (w105720 ?_ ?_) (w105720 ?_ ?_)) (w105720 ?_ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have := w259937 hu0 h1
    omega
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow]
    exact Submodule.mem_span_singleton_self _
  · have := w259937 (w259937 hu0 haK) h2
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right w358853)
  · have := w259937 (w259937 hu0 haK) h3
    omega

end w439130.w906888.w042895.w851393

end

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888 w439130.w906888.w042895
open w439130.w000119 (w701306 w336478 w911179)

namespace w409051

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private abbrev w553746 (r m : ℕ) (y : w667447 r) : v973332 (w049505 r m) := ⟨(y, 0), Nat.succ_pos m⟩

omit [Fact p.Prime] in
private theorem w736138 (y : w667447 r) (N : ℕ) :
    w199037 p (w049505 r m) K (X y ^ N) = monomial (Finsupp.single (w553746 r m y) (p ^ m * N)) 1 := by
  rw [map_pow, ← X_pow_eq_monomial]
  simp [w199037, w317477, w049505, w553746, ← pow_mul]

private theorem w221478 (y : w667447 r) (N : ℕ) (ω : w667447 r → ℝ) :
    v957260 p ω (Finsupp.single (w553746 r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [v957260, Finsupp.weight_single, nsmul_eq_mul]
  simp only [w269440, w049505]
  push_cast
  field_simp
  ring

private theorem w511972 (y : w667447 r) (N : ℕ) {ω : w667447 r → ℝ} {γ : ℝ} (h : N * ω y ≤ γ) :
    w199037 p (w049505 r m) K (X y ^ N) ∈ w271546 p (w049505 r m) K ω γ := by
  rw [w736138]
  refine w606670.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), w221478]
  exact h

private theorem w723373 {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    w701306 q s l m + κ ≤ w336478 1 q r s l m κ := by
  unfold w336478
  have w807921 : 0 < r ^ 4 := by positivity
  have hst : w701306 q s l m + κ ≤ w439130.w000119.w318563 1 q s l m κ (1 + 1) := by
    simp only [w439130.w000119.w318563, w439130.w000119.w649541]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hc : 0 < 100 * 1 * q * r ^ 4 := Nat.mul_pos (Nat.mul_pos (by norm_num) hq) w807921
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hc)

end w409051

open w409051 in
theorem w157567 : w409051 := by
  intro q s l m κ r hq hr p _ K _ δ hδ τ hτ
  have hN : w701306 q s l m + δ ≤ w701306 q s l m + κ := by omega
  have hS := w723373 (s := s) (l := l) (m := m) (κ := κ) hq hr
  refine ⟨w511972 _ _ ?_, w511972 _ _ ?_⟩
  · simp only [Pi.one_apply, mul_one]
    exact_mod_cast hN.trans hS
  · have hw : τ w667447.w136368 ≤ w439130.w000119.w191924 q r (τ ∘ w599952 r) := le_max_left _ _
    have h0 : 0 ≤ τ w667447.w136368 := hτ _
    have hN' : ((w701306 q s l m + δ : ℕ) : ℝ) ≤ (w701306 q s l m : ℝ) + κ := by exact_mod_cast hN
    simp only [w911179, Nat.cast_one, one_mul, sub_self, zero_mul, add_zero]
    exact (mul_le_mul_of_nonneg_right hN' h0).trans (mul_le_mul_of_nonneg_left hw (by positivity))

end w439130.w906888.w042895.w851393

end

namespace w439130.w906888.w042895.w851393

theorem w944140 : w399591 :=
  w354269 w439130.w000119.w851393.w656437 w517309 w156499 w095574 w608858 w079199
      w560817
    w574718 w157567

end w439130.w906888.w042895.w851393

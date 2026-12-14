module
public import P.M46287
import P.M80524
import P.M45463

public section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w000119

namespace w633151

section w206673
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem w333856 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω γ) :
    Q ∈ w271546 p dep K ω γ' :=
  w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

theorem w616815 (ω : ι → ℝ) (c : K) : algebraMap K (v129527 K dep) c ∈ w271546 p dep K ω 0 := by
  have h := w539713 (Submodule.zero_mem (w271546 p dep K ω 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ h

theorem w057133 (N : Submodule K (v129527 K dep)) {c c' : ℝ} (h : c ≤ c') {x : v129527 K dep}
    (hx : x ∈ N * w271546 p dep K 1 c) : x ∈ N * w271546 p dep K 1 c' :=
  Submodule.mul_le.2 (fun _ hu _ w573381 => Submodule.mul_mem_mul hu (w333856 h w573381)) hx

omit [Fact p.Prime] in
theorem w489528 (N N' : Submodule K (v129527 K dep)) {c : ℝ} {x : v129527 K dep} (hx : x ∈ N * w271546 p dep K 1 c) :
    x ∈ (N' ⊔ N) * w271546 p dep K 1 c :=
  Submodule.mul_le.2 (fun _ hu _ w573381 => Submodule.mul_mem_mul (Submodule.mem_sup_right hu) w573381) hx

theorem w413573 (N : Submodule K (v129527 K dep)) {c c' : ℝ} {x y : v129527 K dep}
    (hx : x ∈ N * w271546 p dep K 1 c) (hy : y ∈ w271546 p dep K 1 c') : x * y ∈ N * w271546 p dep K 1 (c + c') := by
  have h : N * w271546 p dep K 1 c * w271546 p dep K 1 c' ≤ N * w271546 p dep K 1 (c + c') := by
    rw [mul_assoc]
    exact Submodule.mul_le.2 fun u hu v w573381 =>
      Submodule.mul_mem_mul hu (Submodule.mul_le.2 (fun f hf g hg => w294710 hf hg) w573381)
  exact h (Submodule.mul_mem_mul hx hy)

theorem w424223 {x y : v129527 K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ w271546 p dep K 1 c)
    (hy : y ∈ w271546 p dep K 1 c) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) ∈ w271546 p dep K 1 (n * c) := by
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  refine w333856 ?_ (w294710 (w539713 hx i) (w539713 hy (n - 1 - i)))
  have h : (i : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.2 (by omega)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h hc

end w206673

section w727860
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem w140458 {N : Submodule K (v129527 K dep)} {a z b φ ψ w300491 E : v129527 K dep} {s : K} (hs : s ≠ 0)
    {K' G g : ℕ} {c Ψ : ℝ} (hΨ : 0 ≤ Ψ)
    (ha : a ∈ w271546 p dep K 1 1) (hz : z ∈ w271546 p dep K 1 1) (hb : b ∈ w271546 p dep K 1 1)
    (hφ : φ ∈ w271546 p dep K 1 1) (hψ : ψ ∈ w271546 p dep K 1 Ψ) (w462405 : w300491 ∈ w271546 p dep K 1 c)
    (hzb : z * b - algebraMap K (v129527 K dep) s ∈ N) (hφψ : φ - a ^ K' * ψ ∈ N)
    (hx : a ^ (K' * G) * E - b ^ g * w300491 ∈ N * w271546 p dep K 1 c)
    (hE : E ∈ (Submodule.span K {ψ ^ G} ⊔ N) * w271546 p dep K 1 c) :
    w300491 ∈ (Submodule.span K {φ ^ G} ⊔ N) * w271546 p dep K 1 (c + 2 * g + K' * G + G * (K' + Ψ + 1)) := by
  rw [Submodule.sup_mul] at hE
  obtain ⟨y, hy, e, he, rfl⟩ := Submodule.mem_sup.1 hE
  obtain ⟨d, hd, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  set x := algebraMap K (v129527 K dep) s with hxs
  set B : ℝ := c + 2 * g + K' * G + G * (K' + Ψ + 1) with hB
  have w079128 : (0 : ℝ) ≤ K' * G := by positivity
  have w401712 : (0 : ℝ) ≤ G * (K' + Ψ + 1) := by positivity
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have w417284 := geom_sum₂_mul x (z * b) g
  have w688451 := geom_sum₂_mul (a ^ K' * ψ) φ G
  set S₁ := ∑ i ∈ Finset.range g, x ^ i * (z * b) ^ (g - 1 - i)
  set S₂ := ∑ i ∈ Finset.range G, (a ^ K' * ψ) ^ i * φ ^ (G - 1 - i)
  have hsplit : x ^ g * w300491 = (z * b - x) * -(S₁ * w300491) + -((a ^ (K' * G) * (ψ ^ G * d + e) - b ^ g * w300491) * z ^ g) +
      e * (z ^ g * a ^ (K' * G)) + (φ - a ^ K' * ψ) * -(S₂ * (z ^ g * d)) + φ ^ G * (z ^ g * d) := by
    rw [pow_mul]
    linear_combination (-w300491) * w417284 - (z ^ g * d) * w688451
  have w276842 : w300491 = (s ^ g)⁻¹ • (x ^ g * w300491) := by
    rw [Algebra.smul_def, ← mul_assoc, hxs, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero g hs), map_one,
      one_mul]
  have hx0 : x ∈ w271546 p dep K 1 2 := w333856 (by norm_num) (w616815 1 s)
  have w108202 : z * b ∈ w271546 p dep K 1 2 := by
    have := w294710 hz hb
    norm_num at this
    exact this
  have w931373 : z ^ g ∈ w271546 p dep K 1 g := by simpa using w539713 hz g
  have haK : a ^ (K' * G) ∈ w271546 p dep K 1 (K' * G) := by simpa using w539713 ha (K' * G)
  have hC : (0 : ℝ) ≤ K' + Ψ + 1 := by positivity
  have w978947 : a ^ K' * ψ ∈ w271546 p dep K 1 (K' + Ψ + 1) :=
    by
    have h1 : a ^ K' ∈ w271546 p dep K 1 K' := by simpa using w539713 ha K'
    exact w333856 (by linarith) (w294710 h1 hψ)
  have hφ' : φ ∈ w271546 p dep K 1 (K' + Ψ + 1) := w333856 (by linarith [Nat.cast_nonneg (α := ℝ) K']) hφ
  rw [w276842, hsplit]
  refine Submodule.smul_mem _ _ (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_)
  · refine w489528 _ _ (Submodule.mul_mem_mul hzb (w333856 ?_ (neg_mem (w294710
      (w424223 (by norm_num) hx0 w108202 g) w462405))))
    linarith
  · exact w489528 _ _ (neg_mem (w057133 _ (by linarith) (w413573 _ hx w931373)))
  · exact w489528 _ _ (w057133 _ (by linarith) (w413573 _ he (w294710 w931373 haK)))
  · refine w489528 _ _ (Submodule.mul_mem_mul hφψ (w333856 ?_ (neg_mem (w294710
      (w424223 hC w978947 hφ' G) (w294710 w931373 hd)))))
    linarith
  · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (w333856 (by linarith) (w294710 w931373 hd))

end w727860

section w673210
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

omit [Fact p.Prime] in
theorem w316171 (h : MvPolynomial (Fin 2) K) :
    ev K _ (w454515 p K r m) (w199037 p (w158898 2 (m + 1)) K h) =
      w199037 p (w049505 r m) K (aeval ![X w667447.w136368, X w667447.v198511] h) := by
  have e : (ev K _ (w454515 p K r m)).comp (w199037 p (w158898 2 (m + 1)) K) =
      (w199037 p (w049505 r m) K).comp (aeval ![(X w667447.w136368 : MvPolynomial (w667447 r) K), X w667447.v198511]) := by
    have hu : ∀ l : Fin 2, (w317477 p (w158898 2 (m + 1)) K l).coeff 0 = X ⟨(l, 0), Nat.succ_pos m⟩ := fun l => by
      simp only [w317477, WittVector.coeff_mk, Nat.succ_pos, dite_true]
    refine algHom_ext fun i => ?_
    fin_cases i <;>
    · simp only [AlgHom.comp_apply, w199037, aeval_X, map_pow, hu]
      rw [ev]
      erw [aeval_X, aeval_X]
      rfl
  exact DFunLike.congr_fun e h

theorem w930597 (i : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (w454515 p K r m i).coeff j ∈ w271546 p (w049505 r m) K 1 (1 * (p : ℝ) ^ j / (p : ℝ) ^ m) := by
  have w573381 : j < m + 1 := Nat.lt_succ_of_le hj
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (w454515 p K r m i).coeff j =
      X (⟨(![w667447.w136368, w667447.v198511] i, j), w573381⟩ : v973332 (w049505 r m)) := by
    fin_cases i <;> simp [w454515, w317477, hj] <;> rfl
  rw [e]
  refine w606670.2 fun a ha => ?_
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  show v957260 p 1 (Finsupp.single _ 1) ≤ _
  simp only [v957260, Finsupp.weight_apply, Pi.one_apply, one_mul]
  erw [Finsupp.sum_single_index (by simp)]
  simp only [w269440, one_smul, w049505, pow_succ]
  field_simp
  rfl

theorem w791322 {γ : ℝ} {Q : v129527 K (w158898 2 (m + 1))} (hQ : Q ∈ w271546 p _ K 1 γ) :
    ev K _ (w454515 p K r m) Q ∈ w271546 p (w049505 r m) K 1 γ := by
  simpa using w751511 p K (w049505 r m) m 1 2 (w454515 p K r m) 1 γ Q zero_le_one (fun _ => zero_le_one)
    (fun i j hj => w930597 i hj) hQ

theorem w533741 (y : w667447 r) : w569591 p K r m y ∈ w271546 p (w049505 r m) K 1 1 := by
  have h := w792518.w059951 (p := p) (dep := w049505 r m) (fun _ => Nat.succ_pos m)
    (X y : MvPolynomial (w667447 r) K) (n := 1) (totalDegree_X _).le
  rw [Nat.cast_one] at h
  exact h

theorem w823009 :
    w199037 p (w049505 r m) K (w314870 K r) ∈ w271546 p (w049505 r m) K 1 (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) := by
  refine w792518.w059951 (fun _ => Nat.succ_pos m) _ ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  have h : ∀ j : Fin (r ^ 2 + 1), (X (w667447.v804236 j) ^ (w357961.w560388.w574028.ex r j - 1) :
      MvPolynomial (w667447 r) K).totalDegree ≤ r ^ 2 := by
    intro j
    rw [totalDegree_X_pow]
    have hj := j.2
    have hr : r ≤ r ^ 2 := Nat.le_self_pow (by norm_num) r
    unfold w357961.w560388.w574028.ex
    split_ifs <;> omega
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  simp

end w673210

section Relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {r m q : ℕ}

theorem w356955 (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    w199037 p (w049505 r m) K (map (v224228 p K m) (w673526 p K r K' g₀ θ s₀ n₀ M 2)) =
      w569591 p K r m w667447.zeta * w569591 p K r m w667447.beta - algebraMap K _ (v224228 p K m s₀) := by
  simp [w673526, v748800, w569591]

theorem w777785 (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    w199037 p (w049505 r m) K (map (v224228 p K m) (w673526 p K r K' g₀ θ s₀ n₀ M 3)) =
      w569591 p K r m w667447.lead - w569591 p K r m w667447.w136368 ^ K' * w199037 p (w049505 r m) K (w314870 K r) := by
  simp [w673526, v748800, w569591, w314870]

end Relations

theorem w601485 {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * w507319 r s l m + w182598 q m * w798814 s l m +
        w798814 s l m * (w182598 q m + (r ^ 2 + 1) * r ^ 2 + 1) + κ ≤ w153624 q r s l m κ := by
  unfold w153624
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have hg : w507319 r s l m ≤ w355979 m * (r * l) :=
    Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have hG : w798814 s l m ≤ w355979 m * l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hC : 2 * (w355979 m * l) ≤ w839360 s l m := by
    unfold w839360 v258190
    nlinarith [Nat.zero_le (w355979 m * s)]
  have w807921 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have w176271 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hΨ : (r ^ 2 + 1) * r ^ 2 ≤ 2 * r ^ 4 := by nlinarith [Nat.one_le_pow 2 r (by omega)]
  have h1 : 2 * w507319 r s l m ≤ r ^ 4 * w839360 s l m := by
    calc 2 * w507319 r s l m ≤ r * (2 * (w355979 m * l)) := by nlinarith
      _ ≤ r ^ 4 * w839360 s l m := Nat.mul_le_mul w807921 hC
  have h2 : w798814 s l m * ((r ^ 2 + 1) * r ^ 2) ≤ r ^ 4 * w839360 s l m := by
    calc w798814 s l m * ((r ^ 2 + 1) * r ^ 2) ≤ w355979 m * l * (2 * r ^ 4) := Nat.mul_le_mul hG hΨ
      _ = r ^ 4 * (2 * (w355979 m * l)) := by ring
      _ ≤ r ^ 4 * w839360 s l m := Nat.mul_le_mul_left _ hC
  have h3 : w798814 s l m ≤ r ^ 4 * w839360 s l m :=
    (hG.trans (by omega)).trans (Nat.le_mul_of_pos_left _ w176271)
  set Y := w182598 q m + w839360 s l m + w701306 q s l m + w318563 1 q s l m κ (1 + 1) with hY
  have hY' : w318563 1 q s l m κ (1 + 1) = 64 * (w701306 q s l m + κ + 1) := by
    simp [w318563, w649541]
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have w722820 : r ^ 4 * w839360 s l m ≤ q * r ^ 4 * Y :=
    calc r ^ 4 * w839360 s l m ≤ q * r ^ 4 * w839360 s l m := by nlinarith
      _ ≤ q * r ^ 4 * Y := Nat.mul_le_mul_left _ (by omega)
  have w594193 : w701306 q s l m + κ ≤ q * r ^ 4 * Y := (show w701306 q s l m + κ ≤ Y by omega).trans (Nat.le_mul_of_pos_left _ hqr)
  have hA : w182598 q m * w798814 s l m = w701306 q s l m := rfl
  have e : w798814 s l m * (w182598 q m + (r ^ 2 + 1) * r ^ 2 + 1) =
      w701306 q s l m + w798814 s l m * ((r ^ 2 + 1) * r ^ 2) + w798814 s l m := by
    rw [← hA]; ring
  rw [hA, e, show w336478 1 q r s l m κ = 100 * (q * r ^ 4 * Y) by unfold w336478; ring]
  omega

end w633151

open w633151 in
theorem w717712 : w633151 := by
  intro w513558 w645379 hRoot w316872 w768928 w225601 w598609 w887421 w668883 w705414 w593669 w831082 q s l m κ r k hq hr hl hk
    p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ _ hδ hO
  classical
  set I := w635708 p K r m k (w673526 p K r (w182598 q m) g₀ θ s₀ n₀ M)
  set w730013 := w153624 q r s l m κ
  set w := w724118 p (w158898 2 (m + 1))
  have hcap := w601485 (s := s) (l := l) (m := m) (κ := κ) hq hr
  have w125809 : (w730013 : ℝ) + 2 * (w507319 r s l m : ℕ) + (w182598 q m : ℕ) * (w798814 s l m : ℕ) +
      (w798814 s l m : ℕ) * ((w182598 q m : ℕ) + (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) + 1) + κ ≤ 2 * w730013 := by
    have h := (Nat.cast_le (α := ℝ)).2 hcap
    push_cast at h ⊢
    linarith
  have w578897 : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold w336478 w182598
    exact Nat.one_le_iff_ne_zero.2 (by simp; omega)
  have hzb : w569591 p K r m w667447.zeta * w569591 p K r m w667447.beta - algebraMap K _ (v224228 p K m s₀) ∈ I := by
    rw [← w356955 (w182598 q m) g₀ θ s₀ n₀ M]
    exact w831082 p K r m k _ 2 w578897
  have hφψ : w569591 p K r m w667447.lead -
      w569591 p K r m w667447.w136368 ^ w182598 q m * w199037 p (w049505 r m) K (w314870 K r) ∈ I := by
    rw [← w777785 (w182598 q m) g₀ θ s₀ n₀ M]
    exact w831082 p K r m k _ 3 w578897
  have hs : v224228 p K m s₀ ≠ 0 := (hs₀.map (v224228 p K m)).ne_zero
  have w998640 : ∀ P' : v129527 K (w158898 2 (m + 1)), P' ∈ w922033 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
      ∀ N₀, P'.IsWeightedHomogeneous w N₀ → ∃ w300491 : v129527 K (w049505 r m),
        w569591 p K r m w667447.w136368 ^ w701306 q s l m * ev K _ (w454515 p K r m) P' -
            w569591 p K r m w667447.beta ^ w507319 r s l m * w300491 ∈ I * w271546 p (w049505 r m) K 1 (w730013 : ℝ) ∧
          w300491 ∈ w271546 p (w049505 r m) K 1 (2 * w730013 : ℝ) ∧
          (∀ τ : w667447 r → ℝ, (∀ x, 0 ≤ τ x) →
            w300491 ∈ w271546 p (w049505 r m) K τ
              ((w701306 q s l m + v258190 s l m) * w191924 q r τ - w507319 r s l m * τ w667447.beta)) ∧
          w300491 ∈ (Submodule.span K {w569591 p K r m w667447.lead ^ w798814 s l m} ⊔ I) *
            w271546 p (w049505 r m) K 1 (2 * w730013 : ℝ) := by
    intro P' hP' N₀ hN₀
    obtain ⟨w300491, hx, w462405, hτ⟩ := w705414 w513558 w645379 hRoot w316872 w768928 w225601 w887421 q s l m κ r k hq hr hl hk p K
      g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM P' N₀ hP' hN₀
    have hE := w593669 w513558 w645379 hRoot w316872 w598609 w887421 q s l m κ r k hq hr hl hk p K g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀
      hM P' N₀ hP' hN₀
    have hc0 : (0 : ℝ) ≤ w730013 := Nat.cast_nonneg _
    refine ⟨w300491, hx, w333856 (by linarith) w462405, hτ, ?_⟩
    exact w057133 _ (by linarith) (w140458 (K' := w182598 q m) (G := w798814 s l m)
      (g := w507319 r s l m) hs (Nat.cast_nonneg _) (w533741 _) (w533741 _) (w533741 _) (w533741 _)
      w823009 w462405 hzb hφψ hx hE)
  obtain ⟨n, f, w332101, hsum⟩ := Submodule.mem_span_set'.1 hO
  choose P hP A hA w239323 using fun i => (w332101 i).2
  set S : Finset ℕ := Finset.univ.biUnion fun i => (P i).support.image (Finsupp.weight w)
  have w572634 : ∀ i, ∑ N ∈ S, weightedHomogeneousComponent w N (P i) = P i := by
    intro i
    conv_rhs => rw [← finsum_weightedHomogeneousComponent w (P i)]
    refine (finsum_eq_sum_of_support_subset _ fun N hN => ?_).symm
    by_contra w790653
    refine hN (weightedHomogeneousComponent_eq_zero_of_notMem w (P i) N fun h' => w790653 ?_)
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h'⟩
  choose w300491 w462405 using fun x : Fin n × S => w998640 _ (w668883 _ _ _ _ _ _ _ _ _ _ (x.2 : ℕ) (hP x.1)) _
    (weightedHomogeneousComponent_isWeightedHomogeneous (x.2 : ℕ) (P x.1))
  set A' : Fin n × S → v129527 K (w049505 r m) := fun x => f x.1 • ev K _ (w454515 p K r m) (A x.1) with w518302
  have hA' : ∀ x, A' x ∈ w271546 p (w049505 r m) K 1 κ := fun x =>
    Submodule.smul_mem _ _ (w791322 (w333856 (Nat.cast_le.2 hδ) (hA x.1)))
  have w640775 : w569591 p K r m w667447.w136368 ^ w701306 q s l m *
      w199037 p (w049505 r m) K (aeval ![X w667447.w136368, X w667447.v198511] h) =
      ∑ x : Fin n × S, w569591 p K r m w667447.w136368 ^ w701306 q s l m *
        ev K _ (w454515 p K r m) (weightedHomogeneousComponent w (x.2 : ℕ) (P x.1)) * A' x := by
    rw [← w316171, ← hsum, map_sum, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, w239323 i, map_mul]
    conv_lhs => rw [← w572634 i]
    rw [map_sum, Finset.sum_mul, Finset.smul_sum, Finset.mul_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun N _ => ?_
    simp only [w518302, Algebra.smul_def]
    ring
  have hdiff : w569591 p K r m w667447.w136368 ^ w701306 q s l m *
      w199037 p (w049505 r m) K (aeval ![X w667447.w136368, X w667447.v198511] h) -
      ∑ x : Fin n × S, w569591 p K r m w667447.beta ^ w507319 r s l m * w300491 x * A' x ∈
        I * w271546 p (w049505 r m) K 1 (2 * w730013 : ℝ) := by
    rw [w640775, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun x _ => ?_
    rw [← sub_mul]
    have hκ := (Nat.cast_le (α := ℝ)).2 (le_trans (Nat.le_add_left κ _) hcap)
    exact w057133 _ (by linarith) (w413573 _ (w462405 x).1 (hA' x))
  set e := (Fintype.equivFin (Fin n × S)).symm
  refine ⟨Fintype.card (Fin n × S), fun j => w300491 (e j), fun j => A' (e j), ?_, fun j =>
    ⟨hA' (e j), (w462405 (e j)).2.1, (w462405 (e j)).2.2.1, (w462405 (e j)).2.2.2⟩⟩
  convert hdiff using 2
  exact Equiv.sum_comp e (fun x => w569591 p K r m w667447.beta ^ w507319 r s l m * w300491 x * A' x)

end w439130.w000119.w851393

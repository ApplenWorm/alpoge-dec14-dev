import P.M84930
import P.M15253

set_option autoImplicit false
noncomputable section
namespace w399838.w922160.w338377
open w581521 MvPolynomial w891328 w909238.w813371
open w909238 (w915899 v644959 v601406)
open v568754 (w403676)
variable {D : w063846} {M k r : ℕ} {θ : w295602 D.n ℝ → Fin r → ℂ} {𝒯 : Finset (Finset (Fin r))}
theorem v663616 (wt : v568754.w654877 D M θ k) (i) : w403676 D (D.w499190 M) k (θ · i) := fun γ g y v => by
  have := ((wt.2 1 (θ · i)).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => by simp⟩).2 γ g y v
  rw [Nat.mul_one] at this
  exact this
theorem w236842 (lv : w581521.F.w249175) (ch : v568754.w832119) (nu : v568754.w181703) (M0 : 0 < M) (bs : D.Base M θ 𝒯) (wt : v568754.w654877 D M θ k) {p} (v : {p} ∈ 𝒯) {n : ℕ}
    {f : _ → ℂ} {E : ℝ} (h : ∀ y ∈ D.X, ‖f y‖ ≤ ‖θ y p‖ * (E * ‖θ y‖ ^ n)) : w964983.w488775 D (k * (n + 1)) f := by
  have : ∀ i, w964983.w488775 D (k * (n + 1)) fun y => θ y p * θ y i ^ n := fun i => v568754.w558391.w013419 lv ch nu M0 bs v (v568754.w271985 bs.w499379 (X i ^ n)).2
    (fun γ g y v => by have := fun i => v663616 wt i γ g y v; simp only [this]; ring) fun y => by simp
  choose c hc using fun i => v568754.w507898.1 (this i)
  refine v568754.w507898.2 ⟨|E| * ∑ i, |c i|, fun y v => ?_⟩
  have : Nonempty (Fin r) := ⟨p⟩
  obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖θ y i‖
  refine (mul_le_mul_of_nonneg_right ((h y v).trans (mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self E) (pow_le_pow_left₀ (norm_nonneg _)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) _) (by positivity) (abs_nonneg E)) (norm_nonneg _))) (by positivity)).trans
    (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left ((hc i y v).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))) (abs_nonneg E)))
  rw [norm_mul, norm_pow]
  ring
theorem v122109 {B ι μ : Type} [Finite ι] {Y : Set B} {ξ : B → ι → ℂ} {Θ : B → μ → ℂ} {N : ℕ} (h : ∀ x ∈ Y, Θ x ≠ 0 ∧ ξ x ≠ 0 ∧ ∃ χ : B → ℂ, χ x ≠ 0 ∧
    ∀ i, ∃ (e : ℕ) (P Q : MvPolynomial μ ℂ), P.IsHomogeneous (e + N) ∧ Q.IsHomogeneous e ∧ eval (Θ x) Q ≠ 0 ∧
      ∀ y ∈ Y, χ y * ξ y i * eval (Θ y) Q = eval (Θ y) P) : v601406 Y ξ Θ := fun x u => by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨a, b, χ, o, h⟩ := h x u
  obtain ⟨t, b⟩ := Function.ne_iff.1 b
  choose e P Q s1 s2 w624511 w886459 using h
  have q : ∀ y ∈ Y, ∀ i, eval (Θ y) (P i * ∏ j ∈ Finset.univ.erase i, Q j) = χ y * ξ y i * ∏ j, eval (Θ y) (Q j) := fun y w i => by
    rw [map_mul, map_prod, ← w886459 i y w, mul_assoc, Finset.mul_prod_erase _ (fun j => eval (Θ y) (Q j)) (Finset.mem_univ i)]
  refine ⟨a, t, ∑ j, e j + N, fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j, fun i => ?_,
    (q x u t).trans_ne (mul_ne_zero (mul_ne_zero o b) (Finset.prod_ne_zero_iff.2 fun j _ => w624511 j)),
    fun y w => ⟨fun i => ?_, fun z => right_ne_zero_of_mul (left_ne_zero_of_mul ((q y w t).symm.trans_ne z))⟩⟩
  · rw [← Finset.add_sum_erase _ e (Finset.mem_univ i), add_right_comm]
    exact (s1 i).mul (IsHomogeneous.prod _ _ _ fun j _ => s2 j)
  · rw [q y w, q y w]; ring
theorem w227644 (lv : w581521.F.w249175) (fr : v568754.w640954) (ho : v568754.w444342) (ch : v568754.w832119) (nu : v568754.w181703) (w603763 : v568754.w812411) : w262555 := by
  rintro D M k n θ 𝒯 M0 - b wt on Γ lm j m η r θ' s R ζ w271445 w269440 B w980156 ⟨-, w330885, full⟩ ⟨E, hE⟩ w457948
  have le : Γ ≤ D.w499190 1 := fun _ u => v568754.w648609 lv (v568754.v905798 lv (lm u))
  obtain ⟨d, d0, w287158, up, w807418⟩ := v568754.w558391.w622782 lv fr ho le
  obtain ⟨k', w456038, w049053, f1, f2⟩ := w457948.form
  obtain ⟨c, hj⟩ := (Nat.dvd_factorial w456038 w049053).trans w269440
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_one.2 (Nat.mul_pos wt.1 (Nat.pos_of_mul_pos_left (hj ▸ w271445 : 0 < k' * c)))
  have e1 : k * j = k' * (l + 1) := by rw [hj, ← hl]; ring
  have lR : l ≤ R := by have := Nat.le_mul_of_pos_left (l + 1) w456038; omega
  choose φ p1 p2 using fun i => up _ _ (f1 i)
  obtain ⟨Θ, rfl⟩ : ∃ Θ : w295602 D.n ℝ → Fin r → ℂ, φ = fun i y => Θ y i := ⟨fun y i => φ i y, rfl⟩
  have w257789 : ∀ i, (Θ · i) ∈ v568754.w457948 D := fun i => (w603763 D _ le).1 ⟨_, p1 i⟩
  have w207706 : ∀ y F, w012146 D.L D.y₀ y F → Θ y = d F ^ k' • (θ' · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  have w579066 := fun y F h => pow_ne_zero k' (d0 y F h)
  have cn : ∀ W ⊆ D.X, v439092 D.L D.y₀ θ' W = w915899 W Θ := fun W hW => Set.ext fun x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, _, div_ne_zero s0 (w579066 y F h), by rw [w207706 y F h, smul_smul, div_mul_cancel₀ _ (w579066 y F h)]; exact e⟩,
      fun ⟨y, a, t, t0, e⟩ => (w287158 y (hW a)).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (w579066 y F h), by rw [e, w207706 y F h, smul_smul]; rfl⟩⟩
  have mem : ∀ y ∈ D.X, Θ y ∈ v439092 D.L D.y₀ θ' D.X := fun y u => cn _ le_rfl ▸ ⟨y, u, 1, one_ne_zero, (one_smul _ _).symm⟩
  choose α a2 using fun m : Fin r × Fin r => full (fun y => Θ y m.1 * Θ y m.2 ^ l) (mul_mem (w257789 m.1) (pow_mem (w257789 m.2) l) :) fun γ g y v => by
    have := fun i => (p1 i).2.1 γ g y v
    simp only [this, e1]; ring
  obtain ⟨a, a1, a3⟩ : ∃ a : Fin r × Fin r → MvPolynomial (Fin m) ℂ, (∀ m, (a m).IsHomogeneous 1) ∧
      ∀ y ∈ D.X, ∀ m, v644959 a (η y) m = Θ y m.1 * Θ y m.2 ^ l := ⟨fun m => ∑ i, C (α m i) * X i,
    fun m => IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _, fun y u m => Eq.trans (by simp [v644959, dotProduct]) (a2 m y u).symm⟩
  have w456816 : ∀ i, (θ · i) ∈ v568754.w457948 D := b.w499379
  have w136914 : ∀ (ι : Type) [Finite ι] (ξ : w295602 D.n ℝ → ι → ℂ) (w : ℕ) (E : ℝ), w < 3 * j → (∀ i, (ξ · i) ∈ v568754.w499379 D ∧ w403676 D Γ (k * w) (ξ · i)) →
      (∀ y ∈ D.X, (∀ i, ‖ξ y i‖ ≤ E * ‖θ y‖ ^ w) ∧ ∀ p, {p} ∈ 𝒯 → ξ y = 0 → θ y p = 0) → v601406 D.X ξ Θ := fun ι _ ξ w E lt h h' =>
    v122109 (N := 3 * (l + 1)) fun x u => by
      obtain ⟨T, v, o⟩ := b.model.w344779 x u
      obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (on T v)
      rw [Finset.prod_singleton] at o
      obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt lt
      refine ⟨fun z => w457948.ne (z ▸ mem x u), mt ((h' x u).2 t v) o, fun y => θ y t ^ (z + 1), pow_ne_zero _ o, fun i => ?_⟩
      obtain ⟨f, w087246, w105579⟩ := w807418 (fun y => θ y t ^ (z + 1) * ξ y i) (k * (w + z + 1)) (mul_mem (pow_mem (w456816 t).1 _) (h i).1 : _ ∈ v568754.w499379 D)
        (fun γ g y v => by have := v663616 wt t γ (lm g) y v; have := (h i).2 γ g y v; simp only [*]; ring) (w236842 lv ch nu M0 b wt v (E := E) fun y v => by
          rw [norm_mul, norm_pow, pow_succ', mul_assoc, pow_add, ← mul_assoc E, mul_comm (E * _)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ t) _) ((h' y v).1 i) (norm_nonneg _)
            (by positivity)) (norm_nonneg _))
      rw [show k * (w + z + 1) = k' * (3 * (l + 1)) by rw [← hz, mul_left_comm, e1, mul_left_comm]] at w087246 w105579
      obtain ⟨e, P, Q, s1, s2, w624511, w886459⟩ := f2 _ f w087246 _ (mem x u)
      refine ⟨e, P, Q, s1, s2, w624511, fun y w => (w287158 y w).elim fun F h => ?_⟩
      have := d0 y F h
      rw [w207706 y F h, w228282.w145791 s1, w228282.w145791 s2, ← w886459 y F h, w105579 y F h, pow_add _ e, pow_mul _ k']
      field_simp
  have w674330 := w136914 _ η j E (by omega) (fun i => ⟨(w330885 i).1.1, (w330885 i).2⟩) fun y u => ⟨fun i => (norm_le_pi_norm _ i).trans (hE y u), fun p _ z => by
    obtain ⟨c, h⟩ := full (fun y => θ y p ^ j) (pow_mem (w456816 p) j :) fun γ g y v => by
      have := v663616 wt p γ (lm g) y v
      simp only [this]; ring
    exact pow_eq_zero_iff w271445.ne' |>.1 ((h y u).trans (z ▸ dotProduct_zero c))⟩
  refine ⟨Θ, l, a, lR, ⟨fun y u => cn _ (Set.singleton_subset_iff.2 u), ⟨one_pos, a1⟩,
    fun y u => ⟨1, one_ne_zero, (funext (a3 y u)).trans (one_smul _ _).symm⟩, w674330⟩, w495459 w674330 a3, ?_, w136914 _ _ 2 1 (by omega) ?_ fun y u => ⟨?_, fun p v z =>
      mul_self_eq_zero.1 ((congrArg (· * θ y p) (pow_one _).symm).trans (congrFun z (⟨p, v⟩, .inl p)))⟩⟩
  rotate_left
  · rintro ⟨p, i | ⟨_, ⟨⟩⟩⟩
    refine ⟨(mul_mem (pow_mem (w456816 p).1 1) (w456816 i).1 : _ ∈ v568754.w499379 D), fun γ g y v => ?_⟩
    have := fun i => v663616 wt i γ (lm g) y v
    simp only [w011396, Sum.elim_inl, this]; ring
  · rintro ⟨p, i | ⟨_, ⟨⟩⟩⟩
    show ‖θ y p ^ 1 * θ y i‖ ≤ _
    rw [norm_mul, pow_one, one_mul, sq]
    gcongr <;> exact norm_le_pi_norm _ _
  obtain ⟨P₀, z0, w617143, w020316⟩ := w457948.alg
  obtain ⟨𝓔, 𝓧, w209388, w574720⟩ := w457948.eqn
  replace w980156 : s ≤ R := by omega
  have ev : ∀ (v : Option (Fin r) → ℂ) P, eval v (map (algebraMap ℤ ℂ) P) = aeval v P := fun _ _ => eval_map _ _ _
  have := K.P.w377051 (w685942 (l := l) (w693945.w641148 (j := 2) B) (w693945.v381367 (w457948.card.trans w980156)) (w693945.v381367 lR)
    (w313822 B z0 ⟨w617143.1.trans w980156, fun m => (w617143.2 m).trans (Nat.cast_le.2 w980156)⟩ w020316) fun P h =>
    ⟨w693945.v381367 ((w209388 P h).1.trans w980156), fun m => ((w209388 P h).2 m).trans (Nat.cast_le.2 (w693945.v381367 w980156))⟩) (w693945.w400815.trans_le (w693945.w743159 (k := 9) (by omega)))
  simp only [ev, Subtype.forall, Subtype.exists, exists_prop] at this
  convert this using 2 with u
  constructor
  · rintro ⟨y, w, s, s0, rfl⟩
    exact ⟨fun o => o.elim ζ (Θ y), s, rfl, w574720.le (mem y w), s0, fun m => congrArg (s * ·) (a3 y w m)⟩
  · rintro ⟨v, s, rfl, h, s0, e⟩
    rw [show v = fun o => o.elim (v none) fun i => v (some i) from funext fun o => by cases o <;> rfl] at h
    obtain ⟨y, w, t, t0, q⟩ := (cn _ le_rfl).le (w574720.ge h)
    refine ⟨y, w, s * t ^ (l + 1), mul_ne_zero s0 (pow_ne_zero _ t0), funext fun m => ?_⟩
    rw [e, congrFun q m.1, congrFun q m.2, Pi.smul_apply _ (v644959 a _), a3 y w]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
end w399838.w922160.w338377

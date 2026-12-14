import P.M83199
import P.M73469
import P.M90990
import P.M01441
import P.M16814

noncomputable section

open MvPolynomial

namespace w439130.w705092.w151119
open v349639 w579987 w020340 w098467

namespace w183268

theorem w542798 {M : Type*} [AddCommMonoid M] (i : Fin 3) (f : Fin 3 → M) :
    ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), f j = f (i + 1) + f (i + 2) := by
  have hs : ({i}ᶜ : Finset (Fin 3)) = {i + 1, i + 2} := by fin_cases i <;> decide
  rw [hs, Finset.sum_pair (by fin_cases i <;> decide)]

theorem w579265 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 3 → R)
    (p : MvPolynomial (Fin 3) R) : φ (eval x p) = eval (φ ∘ x) (map φ p) := by
  rw [eval_map]
  show φ (eval₂ (RingHom.id R) x p) = _
  rw [eval₂_comp_left, RingHom.comp_id]

theorem w003902 {E : v228379} {n : ℕ}
    (h : (X none : w386538) ^ (n + 1) ∣ X none ^ n * rename some E) : E = 0 := by
  obtain ⟨c, hc⟩ := h
  have h1 : rename some E = X none * c := by
    apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero (none : Option w848456)))
    rw [hc]; ring
  have h2 := congrArg (aeval (R := ℤ) (fun o : Option w848456 => o.elim (0 : v228379) X)) h1
  rw [aeval_rename, map_mul, aeval_X] at h2
  have h3 : ((fun o : Option w848456 => o.elim (0 : v228379) X) ∘ some) = X := rfl
  rw [h3, aeval_X_left_apply] at h2
  simpa using h2

def w494919 (i : Fin 3) (δ : ℕ) (l k : Fin 3) : v228379 :=
  eval (w819356 i) (pderiv l (pderiv k (w834734 δ)))

theorem w190621 {i : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) {u : Fin 3 → ℤ} (hu : u i = 0) :
    (X none : w386538) ^ 2 ∣ w043798 i δ u (eval (w819356 i) (w834734 δ)) ∧
    (X none : w386538) ^ 3 ∣ 2 * w043798 i δ u (eval (w819356 i) (w834734 δ)) -
      X none ^ 2 * rename some (∑ j, ∑ k, (u j : v228379) * (u k : v228379) * w494919 i δ j k) ∧
    ∀ k, k ≠ i → ((X none : w386538) ^ 2 ∣ w043798 i δ u (eval (w819356 i) (pderiv k (w834734 δ))) +
      X none * rename some (∑ l, (u l : v228379) * w494919 i δ l k) ∧
      (X none : w386538) ∣ w043798 i δ u (eval (w819356 i) (pderiv k (w834734 δ)))) := by
  set s : w386538 := X none with hs
  set P0 : Fin 3 → w386538 := fun j => rename some (w819356 i j) with hP0
  set V : Fin 3 → w386538 := fun j => (u j : w386538) with hV
  set B := w280741 i δ with w332491
  have hP : w837235 i u = P0 + s • V := by
    funext j; simp [w837235, P0, V, s, smul_eq_mul, mul_comm]
  have w021286 : V i = 0 := by simp [V, hu]
  have hξ : w819356 i i = 1 := by simp [w819356]
  have w428092 : ∀ p : MvPolynomial (Fin 3) v228379,
      eval P0 (map (rename (some : w848456 → Option w848456)).toRingHom p) =
        rename some (eval (w819356 i) p) := by
    intro p; exact (w579265 (rename (R := ℤ) (some : w848456 → Option w848456)).toRingHom (w819356 i) p).symm
  have hB0 : eval P0 B = 0 := by
    rw [w332491, w280741, w428092, w776765 δ _ hξ, map_zero]
  have hB1 : ∀ k, k ≠ i → eval P0 (pderiv k B) = 0 := by
    intro k hk
    rw [w332491, w280741, pderiv_map, w428092, w551895 δ _ hξ hk, map_zero]
  have w347809 : ∀ l k, l ≠ i → k ≠ i → eval P0 (pderiv l (pderiv k B)) = rename some (w494919 i δ l k) := by
    intro l k hl hk
    rw [w332491, w280741, pderiv_map, pderiv_map, w428092, map_sub, map_sub,
      w580540 δ _ _ hl hk, sub_zero]
    rfl
  have w745081 : ∑ k, V k * eval P0 (pderiv k B) = 0 := Finset.sum_eq_zero fun k _ => by
    by_cases hk : k = i
    · rw [hk, w021286, zero_mul]
    · rw [hB1 k hk, mul_zero]
  have e1 : s ^ 2 ∣ eval (w837235 i u) B := by
    have h := w658919 B P0 V s
    rw [Ideal.mem_span_singleton, hB0, w745081, mul_zero, sub_zero, sub_zero] at h
    rwa [hP]
  have e2 : ∀ k, k ≠ i → s ∣ eval (w837235 i u) (pderiv k B) := by
    intro k hk
    have h := w153982 (pderiv k B) P0 V s
    rw [Ideal.mem_span_singleton, hB1 k hk, sub_zero] at h
    rwa [hP]
  have w694113 : ∀ k, k ≠ i → s ^ 2 ∣ eval (w837235 i u) (pderiv k B) -
      s * rename some (∑ l, (u l : v228379) * w494919 i δ l k) := by
    intro k hk
    have h := w658919 (pderiv k B) P0 V s
    have hsum : ∑ l, V l * eval P0 (pderiv l (pderiv k B)) =
        rename some (∑ l, (u l : v228379) * w494919 i δ l k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l = i
      · rw [hl, w021286, hu]; simp
      · rw [w347809 l k hl hk, map_mul, map_intCast]
    rw [Ideal.mem_span_singleton, hB1 k hk, sub_zero, hsum] at h
    rwa [hP]
  have w033666 : s ^ 3 ∣ 2 * eval (w837235 i u) B -
      s ^ 2 * rename some (∑ j, ∑ k, (u j : v228379) * (u k : v228379) * w494919 i δ j k) := by
    have h := w737219 B P0 V s
    have hsum : ∑ j, ∑ k, V j * V k * eval P0 (pderiv j (pderiv k B)) =
        rename some (∑ j, ∑ k, (u j : v228379) * (u k : v228379) * w494919 i δ j k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hj : j = i
      · rw [hj, w021286, hu]; simp
      by_cases hk : k = i
      · rw [hk, w021286, hu]; simp
      rw [w347809 j k hj hk, map_mul, map_mul, map_intCast, map_intCast]
    rw [Ideal.mem_span_singleton, hB0, w745081, hsum] at h
    rw [hP]; simpa using h
  have hQ : ∑ j, V j * rename some (∑ l, (u l : v228379) * w494919 i δ l j) =
      rename some (∑ j, ∑ k, (u j : v228379) * (u k : v228379) * w494919 i δ j k) := by
    simp only [V, Fin.sum_univ_three, map_add, map_mul, map_intCast]; ring
  have w495259 := w665117 (i := i) hδ hu
  refine ⟨?_, ?_, fun k hk => ⟨?_, ?_⟩⟩
  · rw [w495259, pow_two]
    refine dvd_add (dvd_neg.mpr (pow_two s ▸ e1)) (mul_dvd_mul_left s (Finset.dvd_sum fun j _ => ?_))
    by_cases hj : j = i
    · rw [hj, hu]; simp
    · exact dvd_mul_of_dvd_right (e2 j hj) _
  · have hsplit : 2 * w043798 i δ u (eval (w819356 i) (w834734 δ)) -
        s ^ 2 * rename some (∑ j, ∑ k, (u j : v228379) * (u k : v228379) * w494919 i δ j k) =
        -(2 * eval (w837235 i u) B - s ^ 2 * rename some (∑ j, ∑ k, (u j : v228379) * (u k : v228379) * w494919 i δ j k)) +
        2 * s * ∑ j, V j * (eval (w837235 i u) (pderiv j B) -
          s * rename some (∑ l, (u l : v228379) * w494919 i δ l j)) := by
      rw [w495259, ← hQ]; simp only [Fin.sum_univ_three, V]; ring
    rw [hsplit]
    refine dvd_add (dvd_neg.mpr w033666) ?_
    rw [show s ^ 3 = s * s ^ 2 by ring, mul_comm 2 s, mul_assoc]
    refine mul_dvd_mul_left s (dvd_mul_of_dvd_right (Finset.dvd_sum fun j _ => ?_) _)
    by_cases hj : j = i
    · rw [hj, w021286]; simp
    · exact dvd_mul_of_dvd_right (w694113 j hj) _
  · rw [w303382 hδ u hk]
    have := w694113 k hk
    rw [show -eval (w837235 i u) (pderiv k (w280741 i δ)) + s * rename some (∑ l, (u l : v228379) * w494919 i δ l k) =
      -(eval (w837235 i u) (pderiv k B) - s * rename some (∑ l, (u l : v228379) * w494919 i δ l k)) by ring]
    exact dvd_neg.mpr this
  · rw [w303382 hδ u hk]
    exact dvd_neg.mpr (e2 k hk)


theorem w242488 {W : Type*} [CommRing W] {s z0 a w617143 w747348 w020316 w583709 H1 H2 c1 c2 : W}
    (h0 : z0 * a + (w617143 * w747348 + w020316 * w583709) = 0) (m0 : s ^ 2 ∣ z0) (m1 : s ^ 2 ∣ w617143 + s * H1)
    (w066881 : s ^ 2 ∣ w020316 + s * H2) (r1 : s ∣ w747348 - c1) (r2 : s ∣ w583709 - c2) :
    s ^ 2 ∣ s * (H1 * c1 + H2 * c2) := by
  have key : s * (H1 * c1 + H2 * c2) = z0 * a + ((w617143 + s * H1) * w747348 - s * (H1 * (w747348 - c1))) +
      ((w020316 + s * H2) * w583709 - s * (H2 * (w583709 - c2))) := by linear_combination -h0
  have hs : s ^ 2 = s * s := pow_two s
  rw [key]
  refine dvd_add (dvd_add (dvd_mul_of_dvd_left m0 _) (dvd_sub (dvd_mul_of_dvd_left m1 _) ?_))
    (dvd_sub (dvd_mul_of_dvd_left w066881 _) ?_)
  · rw [hs]; exact mul_dvd_mul_left s (dvd_mul_of_dvd_right r1 _)
  · rw [hs]; exact mul_dvd_mul_left s (dvd_mul_of_dvd_right r2 _)

theorem w755559 {W : Type*} [CommRing W]
    {s z0 a w617143 w020316 w302917 w928704 w156768 w612142 Q H1 H2 c w404474 w007664 w271490 w502790 : W}
    (h0 : z0 * a + (w617143 * w617143 * w302917 + w617143 * w020316 * w928704 + (w020316 * w617143 * w156768 + w020316 * w020316 * w612142)) = 0)
    (m0 : s ^ 3 ∣ 2 * z0 - s ^ 2 * Q) (m1 : s ^ 2 ∣ w617143 + s * H1) (w066881 : s ^ 2 ∣ w020316 + s * H2)
    (n1 : s ∣ w617143) (w570428 : s ∣ w020316) (w425014 : s ∣ a - c) (w792734 : s ∣ w302917 - w404474) (w968166 : s ∣ w928704 - w007664)
    (w727754 : s ∣ w156768 - w271490) (w769987 : s ∣ w612142 - w502790) :
    s ^ 3 ∣ s ^ 2 * (Q * c + 2 * (H1 * H1 * w404474 + H1 * H2 * w007664 + H2 * H1 * w271490 + H2 * H2 * w502790)) := by
  have w374175 : ∀ {x y : W}, s ^ 2 ∣ x → s ∣ y → s ^ 3 ∣ x * y := fun hx hy => by
    rw [pow_succ]; exact mul_dvd_mul hx hy
  have w714907 : ∀ {x y : W}, s ∣ x → s ^ 2 ∣ y → s ^ 3 ∣ x * y := fun hx hy => by
    rw [pow_succ']; exact mul_dvd_mul hx hy
  have term : ∀ {w481483 w973183 w825026 w940399 b β : W}, s ^ 2 ∣ w481483 + s * w825026 → s ^ 2 ∣ w973183 + s * w940399 → s ∣ w973183 → s ∣ b - β →
      s ^ 3 ∣ -((w481483 + s * w825026) * (w973183 * b)) + s * (w825026 * ((w973183 + s * w940399) * b)) -
        s ^ 2 * (w825026 * w940399 * (b - β)) := by
    intro w481483 w973183 w825026 w940399 b β hj hk w183657 w744003
    refine dvd_sub (dvd_add (dvd_neg.mpr (w374175 hj (dvd_mul_of_dvd_left w183657 _)))
      (w714907 (dvd_refl s) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hk _) _))) ?_
    exact w374175 (dvd_refl _) (dvd_mul_of_dvd_right w744003 _)
  have key : s ^ 2 * (Q * c + 2 * (H1 * H1 * w404474 + H1 * H2 * w007664 + H2 * H1 * w271490 + H2 * H2 * w502790)) =
      (-((2 * z0 - s ^ 2 * Q) * a) - s ^ 2 * (Q * (a - c))) +
      2 * ((-((w617143 + s * H1) * (w617143 * w302917)) + s * (H1 * ((w617143 + s * H1) * w302917)) - s ^ 2 * (H1 * H1 * (w302917 - w404474))) +
        (-((w617143 + s * H1) * (w020316 * w928704)) + s * (H1 * ((w020316 + s * H2) * w928704)) - s ^ 2 * (H1 * H2 * (w928704 - w007664))) +
        (-((w020316 + s * H2) * (w617143 * w156768)) + s * (H2 * ((w617143 + s * H1) * w156768)) - s ^ 2 * (H2 * H1 * (w156768 - w271490))) +
        (-((w020316 + s * H2) * (w020316 * w612142)) + s * (H2 * ((w020316 + s * H2) * w612142)) - s ^ 2 * (H2 * H2 * (w612142 - w502790)))) := by
    linear_combination 2 * h0
  rw [key]
  refine dvd_add (dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left m0 _)) (w374175 (dvd_refl _) (dvd_mul_of_dvd_right w425014 _)))
    (dvd_mul_of_dvd_right (dvd_add (dvd_add (dvd_add (term m1 m1 n1 w792734) (term m1 w066881 w570428 w968166))
      (term w066881 m1 n1 w727754)) (term w066881 w066881 w570428 w769987)) _)

theorem w556049 (i : Fin 3) (x y : ℤ) (u : Fin 3 → ℤ)
    (hu : u = Pi.single (i + 1) x + Pi.single (i + 2) y) (f : Fin 3 → v228379) :
    ∑ l, (u l : v228379) * f l = x * f (i + 1) + y * f (i + 2) := by
  subst hu
  simp [Pi.single_apply, add_mul, Finset.sum_add_distrib]

theorem w314295 (i : Fin 3) (x y : ℤ) (u : Fin 3 → ℤ)
    (hu : u = Pi.single (i + 1) x + Pi.single (i + 2) y) (f : Fin 3 → Fin 3 → v228379) :
    ∑ j, ∑ k, (u j : v228379) * (u k : v228379) * f j k =
      x * (x * f (i + 1) (i + 1) + y * f (i + 1) (i + 2)) +
        y * (x * f (i + 2) (i + 1) + y * f (i + 2) (i + 2)) := by
  simp only [mul_assoc, ← Finset.mul_sum, w556049 i x y u hu]

theorem w921055 {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ)
    (hΔ : w900539 δ Δ) (i : Fin 3) :
    ∃ (a : v228379) (b : Fin 3 → Fin 3 → v228379),
      v080867 Δ (w834734 δ) = eval (w819356 i) (w834734 δ) * a +
        ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), ∑ k ∈ ({i}ᶜ : Finset (Fin 3)),
          eval (w819356 i) (pderiv j (w834734 δ)) * eval (w819356 i) (pderiv k (w834734 δ)) * b j k ∧
      ∀ l ∈ ({i}ᶜ : Finset (Fin 3)), ∀ m ∈ ({i}ᶜ : Finset (Fin 3)),
        (if l = m then a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
          (b l j + b j l) * eval (w819356 i) (pderiv m (pderiv j (w834734 δ))) ∈ w733341 i δ := by
  have hδ1 : 1 ≤ δ := by omega
  have hδ2 : 2 ≤ δ := by omega
  have hj1 : i + 1 ≠ i := by fin_cases i <;> decide
  have hj2 : i + 2 ≠ i := by fin_cases i <;> decide
  have h12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  have hui : ∀ x y : ℤ, (Pi.single (i + 1) x + Pi.single (i + 2) y : Fin 3 → ℤ) i = 0 := by
    intro x y; simp [hj1.symm, hj2.symm]
  have hD : v080867 Δ (w834734 δ) ∈ w733341 i δ := by
    have h := w455460 i δ (v080867 Δ (w834734 δ))
    rwa [w094766 hδ1 hΔ, sub_zero] at h
  obtain ⟨a, b, hab⟩ := w342792 hD
  rw [w542798] at hab
  have first : ∀ x y : ℤ,
      ((x : v228379) * w494919 i δ (i + 1) (i + 1) + y * w494919 i δ (i + 2) (i + 1)) * v431274 i δ (b (i + 1)) +
      ((x : v228379) * w494919 i δ (i + 1) (i + 2) + y * w494919 i δ (i + 2) (i + 2)) * v431274 i δ (b (i + 2)) = 0 := by
    intro x y
    set u : Fin 3 → ℤ := Pi.single (i + 1) x + Pi.single (i + 2) y with w428303
    have hu : u i = 0 := hui x y
    obtain ⟨m0, -, w066881⟩ := w190621 hδ1 hu
    have h0 := w463561 hδ1 hΔ hu
    rw [hab] at h0
    simp only [map_add, map_mul] at h0
    have r1 := w997296 i δ u (b (i + 1))
    have r2 := w997296 i δ u (b (i + 2))
    rw [Ideal.mem_span_singleton] at r1 r2
    have hd := w242488 h0 m0 (w066881 _ hj1).1 (w066881 _ hj2).1 r1 r2
    have h := w003902 (n := 1) (E := (∑ l, (u l : v228379) * w494919 i δ l (i + 1)) * v431274 i δ (b (i + 1)) +
      (∑ l, (u l : v228379) * w494919 i δ l (i + 2)) * v431274 i δ (b (i + 2))) (by
        rw [pow_one, map_add, map_mul, map_mul]; exact hd)
    rwa [w556049 i x y u w428303, w556049 i x y u w428303] at h
  have hsym : w494919 i δ (i + 2) (i + 1) = w494919 i δ (i + 1) (i + 2) := by
    simp only [w494919]; rw [w601051]
  have w557112 := w529317 i hδ2
  change w494919 i δ (i + 1) (i + 1) * w494919 i δ (i + 2) (i + 2) -
    w494919 i δ (i + 1) (i + 2) * w494919 i δ (i + 2) (i + 1) ≠ 0 at w557112
  have w931234 := first 1 0
  have w704676 := first 0 1
  push_cast at w931234 w704676
  have hb1 : v431274 i δ (b (i + 1)) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left w557112
    linear_combination w494919 i δ (i + 2) (i + 2) * w931234 - w494919 i δ (i + 1) (i + 2) * w704676
  have hb2 : v431274 i δ (b (i + 2)) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left w557112
    linear_combination w494919 i δ (i + 1) (i + 1) * w704676 - w494919 i δ (i + 2) (i + 1) * w931234
  have hm1 : b (i + 1) ∈ w733341 i δ := by
    have h := w455460 i δ (b (i + 1)); rwa [hb1, sub_zero] at h
  have w304552 : b (i + 2) ∈ w733341 i δ := by
    have h := w455460 i δ (b (i + 2)); rwa [hb2, sub_zero] at h
  obtain ⟨w317976, w704652, w195375⟩ := w342792 hm1
  obtain ⟨w321127, w113818, w117257⟩ := w342792 w304552
  rw [w542798] at w195375 w117257
  obtain ⟨a', b', w554030⟩ : ∃ (a' : v228379) (b' : Fin 3 → Fin 3 → v228379),
      v080867 Δ (w834734 δ) = eval (w819356 i) (w834734 δ) * a' +
        ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), ∑ k ∈ ({i}ᶜ : Finset (Fin 3)),
          eval (w819356 i) (pderiv j (w834734 δ)) * eval (w819356 i) (pderiv k (w834734 δ)) * b' j k := by
    refine ⟨a + eval (w819356 i) (pderiv (i + 1) (w834734 δ)) * w317976 +
      eval (w819356 i) (pderiv (i + 2) (w834734 δ)) * w321127,
      fun j k => if j = i + 1 then w704652 k else w113818 k, ?_⟩
    simp only [w542798, h12.symm, ↓reduceIte]
    rw [hab, w195375, w117257]; ring
  refine ⟨a', b', w554030, ?_⟩
  have second : ∀ x y : ℤ,
      ((x : v228379) * (x * w494919 i δ (i + 1) (i + 1) + y * w494919 i δ (i + 1) (i + 2)) +
        y * (x * w494919 i δ (i + 2) (i + 1) + y * w494919 i δ (i + 2) (i + 2))) * v431274 i δ a' +
      2 * (((x : v228379) * w494919 i δ (i + 1) (i + 1) + y * w494919 i δ (i + 2) (i + 1)) *
          ((x : v228379) * w494919 i δ (i + 1) (i + 1) + y * w494919 i δ (i + 2) (i + 1)) * v431274 i δ (b' (i + 1) (i + 1)) +
        ((x : v228379) * w494919 i δ (i + 1) (i + 1) + y * w494919 i δ (i + 2) (i + 1)) *
          ((x : v228379) * w494919 i δ (i + 1) (i + 2) + y * w494919 i δ (i + 2) (i + 2)) * v431274 i δ (b' (i + 1) (i + 2)) +
        ((x : v228379) * w494919 i δ (i + 1) (i + 2) + y * w494919 i δ (i + 2) (i + 2)) *
          ((x : v228379) * w494919 i δ (i + 1) (i + 1) + y * w494919 i δ (i + 2) (i + 1)) * v431274 i δ (b' (i + 2) (i + 1)) +
        ((x : v228379) * w494919 i δ (i + 1) (i + 2) + y * w494919 i δ (i + 2) (i + 2)) *
          ((x : v228379) * w494919 i δ (i + 1) (i + 2) + y * w494919 i δ (i + 2) (i + 2)) * v431274 i δ (b' (i + 2) (i + 2))) = 0 := by
    intro x y
    set u : Fin 3 → ℤ := Pi.single (i + 1) x + Pi.single (i + 2) y with w428303
    have hu : u i = 0 := hui x y
    obtain ⟨-, m1, w066881⟩ := w190621 hδ1 hu
    have h0 := w463561 hδ1 hΔ hu
    rw [w554030] at h0
    simp only [w542798, map_add, map_mul] at h0
    have w425014 := w997296 i δ u a'
    have w792734 := w997296 i δ u (b' (i + 1) (i + 1))
    have w968166 := w997296 i δ u (b' (i + 1) (i + 2))
    have w727754 := w997296 i δ u (b' (i + 2) (i + 1))
    have w769987 := w997296 i δ u (b' (i + 2) (i + 2))
    rw [Ideal.mem_span_singleton] at w425014 w792734 w968166 w727754 w769987
    have hd := w755559 h0 m1 (w066881 _ hj1).1 (w066881 _ hj2).1 (w066881 _ hj1).2 (w066881 _ hj2).2 w425014 w792734 w968166 w727754 w769987
    have h := w003902 (n := 2)
      (E := (∑ j, ∑ k, (u j : v228379) * (u k : v228379) * w494919 i δ j k) * v431274 i δ a' +
        2 * ((∑ l, (u l : v228379) * w494919 i δ l (i + 1)) * (∑ l, (u l : v228379) * w494919 i δ l (i + 1)) *
              v431274 i δ (b' (i + 1) (i + 1)) +
            (∑ l, (u l : v228379) * w494919 i δ l (i + 1)) * (∑ l, (u l : v228379) * w494919 i δ l (i + 2)) *
              v431274 i δ (b' (i + 1) (i + 2)) +
            (∑ l, (u l : v228379) * w494919 i δ l (i + 2)) * (∑ l, (u l : v228379) * w494919 i δ l (i + 1)) *
              v431274 i δ (b' (i + 2) (i + 1)) +
            (∑ l, (u l : v228379) * w494919 i δ l (i + 2)) * (∑ l, (u l : v228379) * w494919 i δ l (i + 2)) *
              v431274 i δ (b' (i + 2) (i + 2)))) (by
        simp only [map_add, map_mul, map_ofNat]; exact hd)
    rwa [w314295 i x y u w428303, w556049 i x y u w428303,
      w556049 i x y u w428303] at h
  have w807052 := second 1 0
  have w799080 := second 0 1
  have w960997 := second 1 1
  push_cast at w807052 w799080 w960997
  rw [hsym] at w807052 w799080 w960997 w557112
  have hM : w494919 i δ (i + 1) (i + 1) * ((v431274 i δ (b' (i + 1) (i + 1)) + v431274 i δ (b' (i + 1) (i + 1))) *
        w494919 i δ (i + 1) (i + 2) + (v431274 i δ (b' (i + 1) (i + 2)) + v431274 i δ (b' (i + 2) (i + 1))) *
        w494919 i δ (i + 2) (i + 2)) +
      w494919 i δ (i + 1) (i + 2) * (v431274 i δ a' + (v431274 i δ (b' (i + 2) (i + 1)) + v431274 i δ (b' (i + 1) (i + 2))) *
        w494919 i δ (i + 1) (i + 2) + (v431274 i δ (b' (i + 2) (i + 2)) + v431274 i δ (b' (i + 2) (i + 2))) *
        w494919 i δ (i + 2) (i + 2)) = 0 := by
    have h2 : (2 : v228379) * (w494919 i δ (i + 1) (i + 1) * ((v431274 i δ (b' (i + 1) (i + 1)) + v431274 i δ (b' (i + 1) (i + 1))) *
        w494919 i δ (i + 1) (i + 2) + (v431274 i δ (b' (i + 1) (i + 2)) + v431274 i δ (b' (i + 2) (i + 1))) *
        w494919 i δ (i + 2) (i + 2)) +
      w494919 i δ (i + 1) (i + 2) * (v431274 i δ a' + (v431274 i δ (b' (i + 2) (i + 1)) + v431274 i δ (b' (i + 1) (i + 2))) *
        w494919 i δ (i + 1) (i + 2) + (v431274 i δ (b' (i + 2) (i + 2)) + v431274 i δ (b' (i + 2) (i + 2))) *
        w494919 i δ (i + 2) (i + 2))) = 0 := by
      linear_combination w960997 - w807052 - w799080
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hcompl : ∀ l : Fin 3, l ≠ i → l = i + 1 ∨ l = i + 2 := by fin_cases i <;> decide
  have hh : ∀ m j, eval (w819356 i) (pderiv m (pderiv j (w834734 δ))) = w494919 i δ m j := fun _ _ => rfl
  intro l hl m hm
  rw [Finset.mem_compl, Finset.mem_singleton] at hl hm
  have hX := w455460 i δ ((if l = m then a' else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
    (b' l j + b' j l) * eval (w819356 i) (pderiv m (pderiv j (w834734 δ))))
  suffices hz : v431274 i δ ((if l = m then a' else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
      (b' l j + b' j l) * eval (w819356 i) (pderiv m (pderiv j (w834734 δ)))) = 0 by
    rwa [hz, sub_zero] at hX
  rw [map_add, map_sum, apply_ite (v431274 i δ), map_zero, w542798]
  simp only [map_mul, map_add]
  rw [w613140 hδ1 hm hj1, w613140 hδ1 hm hj2, hh, hh]
  rcases hcompl l hl with rfl | rfl <;> rcases hcompl m hm with rfl | rfl
  · rw [ite_eq_left rfl]
    refine (mul_eq_zero.mp ?_).resolve_left w557112
    linear_combination w494919 i δ (i + 2) (i + 2) * w807052 - w494919 i δ (i + 1) (i + 2) * hM
  · rw [ite_eq_right h12, hsym]
    refine (mul_eq_zero.mp ?_).resolve_left w557112
    linear_combination w494919 i δ (i + 2) (i + 2) * hM - w494919 i δ (i + 1) (i + 2) * w799080
  · rw [ite_eq_right h12.symm]
    refine (mul_eq_zero.mp ?_).resolve_left w557112
    linear_combination w494919 i δ (i + 1) (i + 1) * hM - w494919 i δ (i + 1) (i + 2) * w807052
  · rw [ite_eq_left rfl, hsym]
    refine (mul_eq_zero.mp ?_).resolve_left w557112
    linear_combination w494919 i δ (i + 1) (i + 1) * w799080 - w494919 i δ (i + 1) (i + 2) * hM

end w183268

end w439130.w705092.w151119

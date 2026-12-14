module
public import P.M70103

@[expose] public section

noncomputable section

namespace w387988.w897473.w861345.v816798

open IsDedekindDomain WithZero Polynomial

private theorem w696981 {a : ℤᵐ⁰} (h : a < 1) : a ≤ exp (-1) := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_le
  rw [← exp_log ha] at h ⊢
  rw [← exp_zero, exp_lt_exp] at h
  rw [exp_le_exp]
  omega

section w410055

variable {K k : Type*} [Field K] [Field k] [Algebra k K] (v : Valuation K ℤᵐ⁰)

theorem w553654 (hk : ∀ c : k, v (algebraMap k K c) ≤ 1) {u : K} (hu : v u ≤ 1)
    (g : k[X]) : v (aeval u g) ≤ 1 := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (v.map_add _ _).trans (max_le hp hq)
  | monomial n c =>
    rw [aeval_monomial, map_mul, map_pow]
    exact mul_le_one' (hk c) (pow_le_one₀ zero_le hu)

theorem w738896 (hk : ∀ c : k, v (algebraMap k K c) ≤ 1) {u w : K} (hu : v u ≤ 1)
    (hw : v w ≤ 1) (g : k[X]) : v (aeval u g - aeval w g) ≤ v (u - w) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact (v.map_add _ _).trans (max_le hp hq)
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, ← mul_sub, ← geom_sum₂_mul, ← mul_assoc, map_mul,
      map_mul]
    refine mul_le_of_le_one_left' (mul_le_one' (hk c) ?_)
    refine (v.map_sum_le fun i _ => ?_)
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one₀ zero_le hu) (pow_le_one₀ zero_le hw)

theorem w576671 (hk : ∀ c : k, v (algebraMap k K c) ≤ 1) {c : k} (hc : c ≠ 0) :
    v (algebraMap k K c) = 1 := by
  refine le_antisymm (hk c) ?_
  have h := hk c⁻¹
  rw [map_inv₀, map_inv₀] at h
  have h0 : v (algebraMap k K c) ≠ 0 := by simp [hc]
  exact (inv_le_one₀ (zero_lt_iff.2 h0)).1 h

end w410055

section Local

variable {B L k : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L] [Field k] [CharZero k] [Algebra k L] (P : HeightOneSpectrum B)

private theorem w649457 (hk : ∀ c : k, P.valuation L (algebraMap k L c) ≤ 1)
    (hres : ∀ b : B, ∃ g : k[X], g ≠ 0 ∧ P.valuation L (aeval (algebraMap B L b) g) < 1)
    {u : L} (hu : P.valuation L u ≤ 1) :
    ∃ g : k[X], P.valuation L (aeval u g) < 1 ∧
      P.valuation L (aeval u (derivative g)) = 1 := by
  set v := P.valuation L
  obtain ⟨y, w883883, z, hz⟩ := w290022 P hu
  obtain ⟨y', i, hi, hyi⟩ := P.isMaximal.exists_inv w883883
  set w := algebraMap B L (y' * z) with w381514
  have hw : v w ≤ 1 := P.valuation_le_one _
  have huw : v (u - w) < 1 := by
    have h2 : u - w = u * algebraMap B L i := by
      have h1 := congrArg (algebraMap B L) hyi
      rw [map_add, map_mul, map_one] at h1
      rw [w381514, map_mul, ← hz]
      linear_combination (-u) * h1
    rw [h2, map_mul]
    calc v u * v (algebraMap B L i) ≤ 1 * v (algebraMap B L i) := mul_le_mul' hu le_rfl
      _ < 1 := by
        rw [one_mul, P.valuation_of_algebraMap]; exact (P.intValuation_lt_one_iff_mem i).2 hi
  obtain ⟨w586492, w878120, hg0⟩ := hres (y' * z)
  have key : ∀ f : k[X], f ≠ 0 → v (aeval w f) < 1 →
      ∃ g : k[X], Irreducible g ∧ v (aeval w g) < 1 := by
    intro f
    refine UniqueFactorizationMonoid.induction_on_prime f (fun h => absurd rfl h) ?_ ?_
    · intro f hf _ hlt
      obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.1 hf
      rw [aeval_C, w576671 v hk hc.ne_zero] at hlt
      exact absurd hlt (lt_irrefl 1)
    · intro f p hf hp ih _ hlt
      rw [map_mul, map_mul] at hlt
      by_cases w683248 : v (aeval w p) < 1
      · exact ⟨p, hp.irreducible, w683248⟩
      · rw [le_antisymm (w553654 v hk hw p) (not_lt.1 w683248), one_mul] at hlt
        exact ih hf hlt
  obtain ⟨g, hg, w731111⟩ := key w586492 w878120 hg0
  obtain ⟨a, b, hab⟩ := hg.separable
  have w964816 : v (aeval w (derivative g)) = 1 := by
    refine le_antisymm (w553654 v hk hw _) (not_lt.1 fun hlt => ?_)
    have h1 := congrArg (aeval w) hab
    rw [map_add, map_mul, map_mul, map_one] at h1
    have h2 := congrArg v h1
    rw [map_one] at h2
    refine absurd ((h2.symm.le.trans (v.map_add _ _)).trans_lt (max_lt ?_ ?_)) (lt_irrefl 1)
    · rw [map_mul]; exact (mul_le_of_le_one_left' (w553654 v hk hw a)).trans_lt w731111
    · rw [map_mul]; exact (mul_le_of_le_one_left' (w553654 v hk hw b)).trans_lt hlt
  refine ⟨g, ?_, ?_⟩
  · rw [← sub_add_cancel (aeval u g) (aeval w g)]
    exact (v.map_add _ _).trans_lt
      (max_lt ((w738896 v hk hu hw g).trans_lt huw) w731111)
  · rw [← add_sub_cancel (aeval w (derivative g)) (aeval u (derivative g)),
      v.map_add_eq_of_lt_left, w964816]
    rw [w964816]
    exact (w738896 v hk hu hw _).trans_lt huw

private theorem w957392 {a b M : ℤᵐ⁰} {N : ℕ} (h : b ≤ max a (M * exp (-(N : ℤ)))) :
    exp (-1) * b ≤ max a (M * exp (-((N + 1 : ℕ) : ℤ))) := by
  have h1 : exp (-1 : ℤ) ≤ 1 := by rw [← exp_zero, exp_le_exp]; norm_num
  rcases le_max_iff.1 h with hb | hb
  · exact ((mul_le_of_le_one_left' h1).trans hb).trans (le_max_left _ _)
  · refine (mul_le_mul' le_rfl hb).trans (le_of_eq_of_le ?_ (le_max_right _ _))
    rw [mul_left_comm, ← exp_add]
    congr 2
    push_cast
    ring

private theorem w302486 (δ : Derivation k L L)
    (hk : ∀ c : k, P.valuation L (algebraMap k L c) ≤ 1)
    (hres : ∀ b : B, ∃ g : k[X], g ≠ 0 ∧ P.valuation L (aeval (algebraMap B L b) g) < 1)
    {M : ℤᵐ⁰} (hM : ∀ b : B, P.valuation L (δ (algebraMap B L b)) ≤ M) {π : B}
    (hπ : P.intValuation π = exp (-1)) (N : ℕ) {u : L} (hu : P.valuation L u ≤ 1) :
    P.valuation L (δ u) ≤ max (P.valuation L (δ (algebraMap B L π))) (M * exp (-(N : ℤ))) := by
  set v := P.valuation L
  induction N generalizing u with
  | zero =>
    obtain ⟨y, w883883, z, hz⟩ := w290022 P hu
    have hy1 := w637877 (L := L) P w883883
    have h : algebraMap B L y * δ u = δ (algebraMap B L z) - u * δ (algebraMap B L y) := by
      rw [← hz, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have h2 := congrArg v h
    rw [map_mul, hy1, one_mul] at h2
    rw [h2, Nat.cast_zero, neg_zero, exp_zero, mul_one]
    refine le_max_of_le_right ((v.map_sub _ _).trans (max_le (hM z) ?_))
    rw [map_mul]
    exact (mul_le_of_le_one_left' hu).trans (hM y)
  | succ N ih =>
    obtain ⟨g, hg, hg'⟩ := w649457 P hk hres hu
    set w004169 := algebraMap B L π
    have w026012 : v w004169 = exp (-1) := by rw [P.valuation_of_algebraMap, hπ]
    have w452736 : w004169 ≠ 0 := fun h0 => by rw [h0, map_zero] at w026012; exact exp_ne_zero w026012.symm
    set w := aeval u g / w004169
    have hw : v w ≤ 1 := by
      rw [map_div₀, w026012]; exact (div_le_one₀ exp_pos).2 (w696981 hg)
    have w731111 : aeval u g = w004169 * w := by simp only [w]; field_simp
    have hd : aeval u (derivative g) * δ u = w * δ w004169 + w004169 * δ w := by
      rw [← smul_eq_mul, ← Derivation.map_aeval, w731111, Derivation.leibniz, smul_eq_mul,
        smul_eq_mul]
      ring
    have h2 := congrArg v hd
    rw [map_mul, hg', one_mul] at h2
    rw [h2]
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_of_le_one_left' hw).trans (le_max_left _ _)
    · rw [map_mul, w026012]
      exact w957392 (ih hw)

theorem w535534 (δ : Derivation k L L)
    (hk : ∀ c : k, P.valuation L (algebraMap k L c) ≤ 1)
    (hres : ∀ b : B, ∃ g : k[X], g ≠ 0 ∧ P.valuation L (aeval (algebraMap B L b) g) < 1)
    {M : ℤᵐ⁰} (hM : ∀ b : B, P.valuation L (δ (algebraMap B L b)) ≤ M)
    {α : L} {e : ℕ} (he0 : 0 < e) (w128750 : P.valuation L α = exp (-(e : ℤ)))
    (w575552 : P.valuation L (δ α) = 1) :
    (∀ u, P.valuation L u ≤ 1 → P.valuation L (δ u) ≤ exp ((e : ℤ) - 1)) ∧
      ∃ π : L, P.valuation L π ≤ 1 ∧ P.valuation L (δ π) = exp ((e : ℤ) - 1) := by
  set v := P.valuation L
  obtain ⟨π, hπ⟩ := P.intValuation_exists_uniformizer
  set w004169 := algebraMap B L π
  set V := v (δ w004169)
  have w026012 : v w004169 = exp (-1) := by rw [P.valuation_of_algebraMap, hπ]
  have w452736 : w004169 ≠ 0 := fun h0 => by rw [h0, map_zero] at w026012; exact exp_ne_zero w026012.symm
  have hα1 : v α ≤ 1 := by rw [w128750, ← exp_zero, exp_le_exp]; omega
  have hD : ∀ (N : ℕ) {u : L}, v u ≤ 1 → v (δ u) ≤ max V (M * exp (-(N : ℤ))) :=
    fun N _ hu => w302486 P δ hk hres hM hπ N hu
  have w740289 : ∀ c : ℤᵐ⁰, c ≠ 0 → ∃ N : ℕ, M * exp (-(N : ℤ)) ≤ c := by
    intro c hc
    rcases eq_or_ne M 0 with w646646 | w646646
    · exact ⟨0, by rw [w646646, zero_mul]; exact zero_le⟩
    · refine ⟨(log M - log c).toNat, ?_⟩
      calc M * exp (-(((log M - log c).toNat : ℕ) : ℤ))
          = exp (log M + -(((log M - log c).toNat : ℕ) : ℤ)) := by rw [exp_add, exp_log w646646]
        _ ≤ exp (log c) := exp_le_exp.2 (by omega)
        _ = c := exp_log hc
  have hV0 : V ≠ 0 := by
    intro hV
    obtain ⟨N, hN⟩ := w740289 (exp (-1)) exp_ne_zero
    have h1 := hD N hα1
    rw [w575552, hV, max_eq_right zero_le] at h1
    have h2 := h1.trans hN
    rw [← exp_zero, exp_le_exp] at h2
    omega
  have hbound : ∀ u, v u ≤ 1 → v (δ u) ≤ V := by
    obtain ⟨N, hN⟩ := w740289 V hV0
    intro u hu
    exact (hD N hu).trans (max_le le_rfl hN)
  set w := α / w004169 ^ e
  have w601777 : v (w004169 ^ e) = exp (-(e : ℤ)) := by
    rw [map_pow, w026012, ← exp_nsmul]; congr 1; simp
  have hwv : v w = 1 := by
    rw [map_div₀, w601777, w128750, div_self exp_ne_zero]
  have w374401 : α = w004169 ^ e * w := by simp only [w]; field_simp
  have w858666 : δ α = w * ((e : L) * w004169 ^ (e - 1) * δ w004169) + w004169 ^ e * δ w := by
    conv_lhs => rw [w374401]
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
      smul_eq_mul]
    ring
  have w000881 : v (e : L) = 1 := by
    rw [← map_natCast (algebraMap k L)]
    exact w576671 v hk (Nat.cast_ne_zero.2 he0.ne')
  have w857782 : v (w * ((e : L) * w004169 ^ (e - 1) * δ w004169)) = exp (1 - (e : ℤ)) * V := by
    rw [map_mul, map_mul, map_mul, hwv, w000881, map_pow, w026012, ← exp_nsmul, one_mul, one_mul]
    congr 2
    simp only [smul_neg, nsmul_eq_mul, mul_one]
    omega
  have w944431 : v (w004169 ^ e * δ w) ≤ exp (-(e : ℤ)) * V := by
    rw [map_mul, w601777]; exact mul_le_mul' le_rfl (hbound w hwv.le)
  have hlt : exp (-(e : ℤ)) * V < exp (1 - (e : ℤ)) * V := by
    rw [← exp_log hV0, ← exp_add, ← exp_add, exp_lt_exp]; omega
  have w790689 : V = exp ((e : ℤ) - 1) := by
    have h1 : v (δ α) = exp (1 - (e : ℤ)) * V := by
      rw [w858666, v.map_add_eq_of_lt_left (w944431.trans_lt (w857782 ▸ hlt)), w857782]
    rw [w575552, ← exp_log hV0, ← exp_add, ← exp_zero, exp_inj] at h1
    rw [← exp_log hV0, exp_inj]
    omega
  exact ⟨fun u hu => w790689 ▸ hbound u hu, w004169, P.valuation_le_one π, w790689⟩

end Local

end w387988.w897473.w861345.v816798

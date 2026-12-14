module
public import P.M94211

@[expose] public section

noncomputable section
namespace w439130.w843312
open w387988.w897473 Finset PowerSeries

namespace w349289

section Leibniz
variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] (D : Derivation k R R)

theorem w414711 {α : Type} (s : Finset α) (g : α → R) (n : ℕ) :
    (⇑D)^[n] (∑ a ∈ s, g a) = ∑ a ∈ s, (⇑D)^[n] (g a) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

theorem v349721 (n : ℕ) (a b : R) :
    (⇑D)^[n] (a * b) = ∑ w842588 ∈ antidiagonal n, n.choose w842588.1 • ((⇑D)^[w842588.1] a * (⇑D)^[w842588.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := R) (fun i j => (⇑D)^[i] a * (⇑D)^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz, smul_eq_mul,
      smul_add, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun w842588 hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, mul_comm]

end Leibniz

section Taylor
variable {k R : Type} [CommRing k] [Field R] [CharZero R] [Algebra k R] (D : Derivation k R R)

def v393700 (f : R) : PowerSeries R := PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • (⇑D)^[n] f

theorem w272813 (f : R) (n : ℕ) : coeff n (v393700 D f) = ((n.factorial : ℚ)⁻¹) • (⇑D)^[n] f :=
  coeff_mk _ _

theorem w554940 {c : R} (hc : D c = 0) : v393700 D c = C c := by
  ext (_ | n)
  · simp [w272813]
  · simp [w272813, Function.iterate_succ_apply, hc]

theorem w682616 (f g : R) : v393700 D (f + g) = v393700 D f + v393700 D g := by
  ext n
  simp [w272813, iterate_map_add, smul_add]

theorem v562307 (f g : R) : v393700 D (f * g) = v393700 D f * v393700 D g := by
  ext n
  rw [coeff_mul, w272813, v349721, smul_sum]
  refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
  obtain rfl : i + j = n := mem_antidiagonal.1 hij
  have h : ((i + j).choose j : R) * i.factorial * j.factorial = (i + j).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  have hi : (i.factorial : R) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hj : (j.factorial : R) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hc : ((i + j).choose j : R) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_left _ _)).ne'
  simp only [w272813, Rat.smul_def, nsmul_eq_mul, Rat.cast_inv, Rat.cast_natCast]
  rw [Nat.choose_symm_add, ← h]
  field_simp

def w731897 : R →+* PowerSeries R where
  toFun := v393700 D
  map_one' := w554940 D D.map_one_eq_zero
  map_mul' := v562307 D
  map_zero' := (w554940 D (map_zero D)).trans (map_zero C)
  map_add' := w682616 D

end Taylor

section Points
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι : Type} [DecidableEq ι]
  {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)}

theorem w218766 (p : 𝓑.v185394 ⊕ ι) (f : K) (n : ℕ) :
    (⇑(P.pd p))^[n] (P.x p f) = P.x p ((⇑𝓑.D)^[n] f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, P.w981607, ↓reduceIte]

theorem w411585 {p q : 𝓑.v185394 ⊕ ι} (h : p ≠ q) (f : K) : P.pd p (P.x q f) = 0 := by
  simp [P.w981607, h]

theorem w155342 (p : 𝓑.v185394 ⊕ ι) (f : K) : v393700 (P.pd p) (P.x p f) = PowerSeries.mk (w512715 P p f) := by
  ext n
  rw [w272813, coeff_mk, w512715, w218766]

theorem w289881 (p : 𝓑.v185394 ⊕ ι) : PowerSeries.mk (w512715 P p 𝓑.t) = X + C (P.x p 𝓑.t) := by
  ext (_ | _ | n)
  · simp [w512715]
  · simp [w512715, 𝓑.w308399]
  · simp [w512715, Function.iterate_succ_apply, 𝓑.w308399, coeff_X]

theorem w542303 [CharZero k] (𝓑 : v354052 k K) : ∑ l, 𝓑.dual l * 𝓑.ω l = 1 := by
  classical
  open IntermediateField in
  have : CharZero k⟮𝓑.t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮𝓑.t⟯).injective
  have : FiniteDimensional k⟮𝓑.t⟯ K := 𝓑.ω.finiteDimensional_of_finite
  have w430188 : ∀ (v : K) l, 𝓑.ω.repr v l = Algebra.trace k⟮𝓑.t⟯ K (v * 𝓑.dual l) := by
    intro v l
    conv_rhs => rw [← 𝓑.ω.sum_repr v]
    simp only [sum_mul, map_sum, smul_mul_assoc, LinearMap.map_smul, 𝓑.w075722, smul_eq_mul, mul_ite,
      mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  have w592256 : ∀ y : K, Algebra.trace k⟮𝓑.t⟯ K (y * ∑ l, 𝓑.dual l * 𝓑.ω l) = Algebra.trace k⟮𝓑.t⟯ K y := by
    intro y
    rw [Algebra.trace_eq_matrix_trace 𝓑.ω y, Matrix.trace]
    simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, w430188, mul_sum, map_sum]
    exact sum_congr rfl fun l _ => by ring_nf
  by_contra w713276
  have h0 := w592256 (∑ l, 𝓑.dual l * 𝓑.ω l - 1)⁻¹
  rw [← sub_eq_zero, ← map_sub, ← mul_sub_one, inv_mul_cancel₀ (sub_ne_zero.2 w713276), ← map_one (algebraMap k⟮𝓑.t⟯ K),
    Algebra.trace_algebraMap, Module.finrank_eq_card_basis 𝓑.ω, nsmul_eq_mul, mul_one] at h0
  exact (Nat.cast_ne_zero.2 (Fintype.card_ne_zero)) h0

end Points

section Series
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι : Type} [DecidableEq ι]
  {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} {Y : v938478 P}

def w907463 (𝒪 : w262670 Y) (p : 𝓑.v185394 ⊕ ι) (f : Y.E) (F : PowerSeries P.L) : Prop :=
  ∃ h : f ∈ 𝒪.O (𝒪.pt p), 𝒪.w488423 p ⟨f, h⟩ = F

variable {𝒪 : w262670 Y} {p : 𝓑.v185394 ⊕ ι} {f g : Y.E} {F G : PowerSeries P.L}

theorem w907463.v525716 (h : w907463 𝒪 p f F) (n : ℕ) : 𝒪.coeff p n f = coeff n F := by
  obtain ⟨hf, rfl⟩ := h
  simp [w262670.coeff, hf]

theorem w907463.v633342 (hF : w907463 𝒪 p f F) (hG : w907463 𝒪 p f G) : F = G := by
  obtain ⟨_, rfl⟩ := hF
  obtain ⟨_, rfl⟩ := hG
  rfl

theorem w907463.add (hf : w907463 𝒪 p f F) (hg : w907463 𝒪 p g G) : w907463 𝒪 p (f + g) (F + G) := by
  obtain ⟨hf, rfl⟩ := hf
  obtain ⟨hg, rfl⟩ := hg
  exact ⟨add_mem hf hg, map_add (𝒪.w488423 p) ⟨f, hf⟩ ⟨g, hg⟩⟩

theorem w907463.v121055 (hf : w907463 𝒪 p f F) (hg : w907463 𝒪 p g G) : w907463 𝒪 p (f - g) (F - G) := by
  obtain ⟨hf, rfl⟩ := hf
  obtain ⟨hg, rfl⟩ := hg
  exact ⟨sub_mem hf hg, map_sub (𝒪.w488423 p) ⟨f, hf⟩ ⟨g, hg⟩⟩

theorem w907463.mul (hf : w907463 𝒪 p f F) (hg : w907463 𝒪 p g G) : w907463 𝒪 p (f * g) (F * G) := by
  obtain ⟨hf, rfl⟩ := hf
  obtain ⟨hg, rfl⟩ := hg
  exact ⟨mul_mem hf hg, map_mul (𝒪.w488423 p) ⟨f, hf⟩ ⟨g, hg⟩⟩

theorem w907463.smul (c : P.L) (hf : w907463 𝒪 p f F) : w907463 𝒪 p (c • f) (c • F) := by
  obtain ⟨hf, rfl⟩ := hf
  exact ⟨Subalgebra.smul_mem _ hf c, map_smul (𝒪.w488423 p) c ⟨f, hf⟩⟩

theorem w784582 : w907463 𝒪 p 1 1 := ⟨one_mem _, map_one _⟩

theorem w110270 (c : P.L) : w907463 𝒪 p (algebraMap P.L Y.E c) (C c) :=
  ⟨Subalgebra.algebraMap_mem _ c, ((𝒪.w488423 p).commutes c).trans (by simp)⟩

theorem w907463.pow (hf : w907463 𝒪 p f F) (N : ℕ) : w907463 𝒪 p (f ^ N) (F ^ N) := by
  induction N with
  | zero => simpa using (w784582 : w907463 𝒪 p 1 1)
  | succ N ih => simpa [pow_succ] using ih.mul hf

theorem w907463.v078602 {α : Type} (s : Finset α) {f : α → Y.E} {F : α → PowerSeries P.L}
    (h : ∀ a ∈ s, w907463 𝒪 p (f a) (F a)) : w907463 𝒪 p (∑ a ∈ s, f a) (∑ a ∈ s, F a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨zero_mem _, map_zero _⟩
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun b hb => h b (mem_insert_of_mem hb))

variable (𝒪 p)

theorem w464095 : w907463 𝒪 p (Y.v901826 p) X := ⟨𝒪.w486123 p, 𝒪.w090390 p⟩

theorem w191232 (l : Fin (𝓑.m + 1)) :
    w907463 𝒪 p (Y.y (𝓑.ω l)) (PowerSeries.mk (w512715 P p (𝓑.ω l))) :=
  ⟨𝒪.w566108 p l, by ext n; rw [𝒪.w804205, coeff_mk, w512715]⟩

theorem w566424 (q : 𝓑.v185394 ⊕ ι) :
    w907463 𝒪 p (Y.v901826 q) (X + C (P.x p 𝓑.t - P.x q 𝓑.t)) := by
  have : Y.v901826 q = Y.v901826 p + algebraMap P.L Y.E (P.x p 𝓑.t - P.x q 𝓑.t) := by
    simp only [v938478.v901826, map_sub]
    ring
  rw [this]
  exact (w464095 𝒪 p).add (w110270 _)

theorem w599007 {q : 𝓑.v185394 ⊕ ι} (h : p ≠ q) :
    ∃ G, w907463 𝒪 p (Y.v901826 q)⁻¹ G ∧ G * (X + C (P.x p 𝓑.t - P.x q 𝓑.t)) = 1 := by
  have hG : w907463 𝒪 p (Y.v901826 q)⁻¹ _ := ⟨𝒪.inv_mem p q h, rfl⟩
  refine ⟨_, hG, ?_⟩
  have h1 := hG.mul (w566424 𝒪 p q)
  rw [inv_mul_cancel₀ (𝒪.w405222 q)] at h1
  exact h1.v633342 w784582

variable {𝒪 p}

theorem w907463.w598812 (h : w907463 𝒪 p f (X * G)) : w907463 𝒪 p (f / Y.v901826 p) G := by
  obtain ⟨hf, hfG⟩ := h
  have hmem := 𝒪.div_mem p ⟨f, hf⟩ (by rw [hfG]; simp)
  have h0 : w907463 𝒪 p (f / Y.v901826 p) (𝒪.w488423 p ⟨_, hmem⟩) := ⟨hmem, rfl⟩
  have h1 := h0.mul (w464095 𝒪 p)
  rw [div_mul_cancel₀ _ (𝒪.w405222 p)] at h1
  refine ⟨hmem, mul_right_cancel₀ (X_ne_zero (R := P.L)) ?_⟩
  rw [(h1.v633342 ⟨hf, hfG⟩), mul_comm]

theorem w907463.w628084 : ∀ (N : ℕ) {G : PowerSeries P.L}, w907463 𝒪 p f (X ^ N * G) →
    w907463 𝒪 p (f / Y.v901826 p ^ N) G
  | 0, _, h => by simpa using h
  | N + 1, G, h => by
    have := (w907463.w628084 N (G := X * G) (by rwa [← mul_assoc, ← pow_succ])).w598812
    rwa [div_div, ← pow_succ] at this

end Series

section w639649
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι : Type} [DecidableEq ι]
  {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} {Y : v938478 P}

theorem w292199 (j : 𝓑.v185394 ⊕ ι) (c : P.L) {g : Y.E} (hg : Y.pd j g = 0) : Y.pd j (c • g) = P.pd j c • g := by
  rw [Algebra.smul_def, Derivation.leibniz, hg, smul_zero, zero_add, Y.w871231, smul_eq_mul, Algebra.smul_def,
    mul_comm]

theorem w798771 (j : 𝓑.v185394 ⊕ ι) (c : P.L) {g : Y.E} (hg : Y.pd j g = 0) (n : ℕ) :
    (⇑(Y.pd j))^[n] (c • g) = ((⇑(P.pd j))^[n] c) • g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, w292199 j _ hg, Function.iterate_succ_apply']

theorem w304790 (j p : 𝓑.v185394 ⊕ ι) : Y.pd j (Y.v901826 p) = -algebraMap P.L Y.E (P.pd j (P.x p 𝓑.t)) := by
  rw [v938478.v901826, map_sub, Y.w286263, Y.w871231, zero_sub]

theorem w411860 {j p : 𝓑.v185394 ⊕ ι} (h : Y.pd j (Y.v901826 p) = -1) (s : ℕ) :
    (⇑(Y.pd j))^[s] (Y.v901826 p)⁻¹ = s.factorial • (Y.v901826 p)⁻¹ ^ (s + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, map_nsmul, Derivation.leibniz_pow, Derivation.leibniz_inv, h]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    push_cast
    ring

theorem w155532 (l : ι) (q : 𝓑.v185394) : Y.pd (.inr l) (Y.kernel (.inl q)) = 0 := by
  have w713276 : (Sum.inr l : 𝓑.v185394 ⊕ ι) ≠ .inl q := Sum.inr_ne_inl
  rw [v938478.kernel, Derivation.leibniz_div, map_sum, w304790, w411585 w713276]
  simp [w292199 _ _ (Y.w286263 _ _), w411585 w713276]

theorem w524586 (l : ι) (n : ℕ) : Y.v798554 l n = ∑ l', ∑ r ∈ range (n + 1), w512715 P (.inr l) (𝓑.dual l') r •
    (Y.y (𝓑.ω l') * (Y.v901826 (.inr l))⁻¹ ^ (n - r + 1)) - ∑ j, w079359 P l n j • Y.kernel (.inl j) := by
  have hD : Y.pd (.inr l) (Y.v901826 (.inr l)) = -1 := by
    rw [w304790, P.w981607]
    simp [𝓑.w308399]
  have hA : ∀ r, (⇑(Y.pd (.inr l)))^[r] (∑ l', P.x (.inr l) (𝓑.dual l') • Y.y (𝓑.ω l')) =
      ∑ l', P.x (.inr l) ((⇑𝓑.D)^[r] (𝓑.dual l')) • Y.y (𝓑.ω l') := fun r => by
    rw [w414711]
    exact sum_congr rfl fun l' _ => by rw [w798771 _ _ (Y.w286263 _ _), w218766]
  rw [v938478.v798554, iterate_map_sub, w414711, v938478.kernel, div_eq_mul_inv, v349721,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_sub]
  simp only [hA, w411860 hD, w798771 _ _ (w155532 l _)]
  congr 1
  · simp only [sum_mul, smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l' _ => sum_congr rfl fun r hr => ?_
    have hr : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
    have h : (n.choose r : Y.E) * r.factorial * (n - r).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr
    have h1 : (r.factorial : Y.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h2 : ((n - r).factorial : Y.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h3 : (n.choose r : Y.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hr).ne'
    simp only [w512715, Algebra.smul_def, map_mul, map_inv₀, map_natCast, eq_natCast]
    rw [← h]
    field_simp
  · rw [smul_sum]
    exact sum_congr rfl fun j _ => by rw [w079359, smul_assoc]

end w639649

section Expansion
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι : Type} [DecidableEq ι]
  {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} {Y : v938478 P}

theorem w876658 {δ : P.L} {G : PowerSeries P.L} (hG : G * (X + C δ) = 1) (N : ℕ) :
    G ^ (N + 1) = PowerSeries.mk (w941002 P δ (N + 1)) := by
  have hδ : δ ≠ 0 := by
    rintro rfl
    have := congrArg constantCoeff hG
    simp at this
  have h0 := congrArg (rescale (-δ⁻¹)) (mk_add_choose_mul_one_sub_pow_eq_one (S := P.L) (d := N))
  rw [map_mul, map_pow, map_sub, map_one, rescale_X] at h0
  have hH : PowerSeries.mk (w941002 P δ (N + 1)) =
      C (δ⁻¹ ^ (N + 1)) * rescale (-δ⁻¹) (PowerSeries.mk fun b => ((N + b).choose N : P.L)) := by
    ext b
    rw [coeff_mk, coeff_C_mul, coeff_rescale, coeff_mk, w941002, Nat.choose_symm_add,
      show N + 1 + b - 1 = N + b by omega]
    ring
  have hX : (X + C δ) ^ (N + 1) = C (δ ^ (N + 1)) * (1 - C (-δ⁻¹) * X) ^ (N + 1) := by
    rw [map_pow, ← mul_pow, mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_neg, mul_inv_cancel₀ hδ, map_neg,
      map_one]
    ring
  have w674471 : PowerSeries.mk (w941002 P δ (N + 1)) * (X + C δ) ^ (N + 1) = 1 := by
    rw [hH, hX, mul_mul_mul_comm, ← map_mul, ← mul_pow, inv_mul_cancel₀ hδ, one_pow, map_one, one_mul, h0]
  calc G ^ (N + 1) = G ^ (N + 1) * (PowerSeries.mk (w941002 P δ (N + 1)) * (X + C δ) ^ (N + 1)) := by
        rw [w674471, mul_one]
    _ = PowerSeries.mk (w941002 P δ (N + 1)) * (G * (X + C δ)) ^ (N + 1) := by rw [mul_pow]; ring
    _ = PowerSeries.mk (w941002 P δ (N + 1)) := by rw [hG, one_pow, mul_one]

theorem w631653 (𝒪 : w262670 Y) (i : ι) (q : 𝓑.v185394) :
    w907463 𝒪 (.inr i) (Y.kernel (.inl q)) (v393700 (P.pd (.inr i)) (w989807 P i q)) := by
  have w713276 : (Sum.inr i : 𝓑.v185394 ⊕ ι) ≠ .inl q := Sum.inr_ne_inl
  obtain ⟨G, hG, hGX⟩ := w599007 𝒪 (.inr i) w713276
  have hδ : P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t ≠ 0 := by
    intro h
    have := congrArg constantCoeff hGX
    simp [h] at this
  have hk := (w907463.v078602 univ fun l _ =>
    (w191232 𝒪 (.inr i) l).smul (P.x (.inl q) (𝓑.dual l))).mul hG
  rw [← div_eq_mul_inv, ← v938478.kernel] at hk
  convert hk using 1
  have hc : ∀ f, v393700 (P.pd (.inr i)) (P.x (.inl q) f) = C (P.x (.inl q) f) :=
    fun f => w554940 _ (w411585 w713276 f)
  have w728137 : v393700 (P.pd (.inr i)) (w989807 P i q) * (X + C (P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t)) =
      ∑ l, P.x (.inl q) (𝓑.dual l) • PowerSeries.mk (w512715 P (.inr i) (𝓑.ω l)) := by
    have e1 := map_mul (w731897 (P.pd (.inr i))) (w989807 P i q) (P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t)
    rw [w989807, div_mul_cancel₀ _ hδ, map_sum, map_sub] at e1
    simp only [map_mul] at e1
    change _ = v393700 _ _ * (v393700 _ _ - v393700 _ _) at e1
    rw [hc, w155342, w289881] at e1
    rw [← w989807] at e1
    rw [map_sub, ← add_sub_assoc, ← e1]
    refine sum_congr rfl fun l _ => ?_
    change v393700 _ _ * v393700 _ _ = _
    rw [hc, w155342, smul_eq_C_mul]
  calc v393700 (P.pd (.inr i)) (w989807 P i q)
      = v393700 (P.pd (.inr i)) (w989807 P i q) * ((X + C (P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t)) * G) := by
        rw [mul_comm _ G, hGX, mul_one]
    _ = _ := by rw [← mul_assoc, w728137]

end Expansion

section w712526
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι : Type}
  [DecidableEq ι] {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} {Y : v938478 P}

theorem w094645 (𝒪 : w262670 Y) {l i : ι} (hli : l ≠ i) (n j : ℕ) :
    𝒪.coeff (.inr i) j (Y.w178487 l n i) = w037222 P l n i j := by
  have w713276 : (Sum.inr i : 𝓑.v185394 ⊕ ι) ≠ .inr l := fun h => hli (Sum.inr_injective h).symm
  obtain ⟨G, hG, hGX⟩ := w599007 𝒪 (.inr i) w713276
  have hs := (w907463.v078602 univ fun l' _ => w907463.v078602 (range (n + 1)) fun r _ =>
      ((w191232 𝒪 (.inr i) l').mul (hG.pow (n - r + 1))).smul
        (w512715 P (.inr l) (𝓑.dual l') r)).v121055
    (w907463.v078602 univ fun q _ => (w631653 𝒪 i q).smul (w079359 P l n q))
  rw [← w524586] at hs
  simp only [v938478.w178487, hli, ↓reduceIte, sub_zero, hs.v525716, w037222]
  simp only [map_sub, map_sum, coeff_smul, smul_eq_mul, w272813, w876658 hGX, coeff_mul,
    coeff_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem w912420 [CharZero k] (𝒪 : w262670 Y) (i : ι) (n j : ℕ) :
    𝒪.coeff (.inr i) j (Y.w178487 i n i) = w037222 P i n i j := by
  have hπ : Y.v901826 (.inr i) ≠ 0 := 𝒪.w405222 _
  set T := fun f => PowerSeries.mk (w512715 P (.inr i) f) with hT
  set Q := ∑ q, w079359 P i n q • (X ^ (n + 1) * v393700 (P.pd (.inr i)) (w989807 P i q)) with hQ
  set F := (∑ l', ∑ r ∈ range (n + 1), w512715 P (.inr i) (𝓑.dual l') r • (T (𝓑.ω l') * X ^ r)) - Q - 1
    with hF
  have hs : w907463 𝒪 (.inr i) (Y.v901826 (.inr i) ^ (n + 1) * Y.w178487 i n i) F := by
    have h := ((w907463.v078602 univ fun l' _ => w907463.v078602 (range (n + 1)) fun r _ =>
      ((w191232 𝒪 (.inr i) l').mul ((w464095 𝒪 (.inr i)).pow r)).smul
        (w512715 P (.inr i) (𝓑.dual l') r)).v121055
      (w907463.v078602 univ fun q _ => (((w464095 𝒪 (.inr i)).pow (n + 1)).mul
        (w631653 𝒪 i q)).smul (w079359 P i n q))).v121055 w784582
    convert h using 1
    simp only [v938478.w178487, ↓reduceIte, w524586, mul_sub, mul_sum, mul_smul_comm]
    congr 1
    · congr 1
      refine sum_congr rfl fun l' _ => sum_congr rfl fun r hr => ?_
      have hr : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
      rw [show n + 1 = r + (n - r + 1) by omega, pow_add, inv_pow]
      field_simp
    · rw [← mul_pow, mul_inv_cancel₀ hπ, one_pow]
  have w637352 : ∀ l', X ^ (n + 1) ∣ T (𝓑.dual l') -
      ∑ r ∈ range (n + 1), C (w512715 P (.inr i) (𝓑.dual l') r) * X ^ r := by
    intro l'
    rw [X_pow_dvd_iff]
    intro m hm
    simp [hT, mem_range.2 hm]
  have w313712 : ∑ l', T (𝓑.dual l') * T (𝓑.ω l') = 1 := by
    have e := congrArg (w731897 (P.pd (.inr i)) ∘ P.x (.inr i)) (w542303 𝓑)
    simp only [Function.comp_apply, map_sum, map_mul, map_one] at e
    rw [← e]
    exact sum_congr rfl fun l' _ => by simp only [hT]; rw [← w155342, ← w155342]; rfl
  have hdvd : X ^ (n + 1) ∣ F := by
    have e : F = ∑ l', (∑ r ∈ range (n + 1), C (w512715 P (.inr i) (𝓑.dual l') r) * X ^ r -
        T (𝓑.dual l')) * T (𝓑.ω l') - Q := by
      simp only [hF, sub_mul, sum_sub_distrib, w313712, sum_mul]
      rw [sub_right_comm]
      congr 2
      exact sum_congr rfl fun l' _ => sum_congr rfl fun r _ => by rw [smul_eq_C_mul]; ring
    rw [e]
    refine dvd_sub (dvd_sum fun l' _ => dvd_mul_of_dvd_left ?_ _) (dvd_sum fun q _ => ?_)
    · rw [← dvd_neg, neg_sub]
      exact w637352 l'
    · rw [smul_eq_C_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨F', hF'⟩ := hdvd
  have h := (hF' ▸ hs).w628084 (n + 1)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hπ)] at h
  rw [h.v525716, ← coeff_X_pow_mul F' (n + 1) j, ← hF', hF, hQ, w037222]
  simp only [↓reduceIte, map_sub, map_sum, coeff_smul, smul_eq_mul, coeff_X_pow_mul, w272813, coeff_one,
    hT, coeff_mul_X_pow', coeff_mk]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero]
  congr 1
  refine sum_congr rfl fun l' _ => sum_congr rfl fun r hr => ?_
  have hr : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
  have hle : r ≤ j + (n + 1) := by omega
  simp only [hle, ↓reduceIte, show j + (n + 1) - r = j + n + 1 - r by omega]

end w712526

end w349289

open w349289 in
theorem w470332 : w349289 := by
  intro k K _ _ _ _ 𝓑 ι _ P Y 𝒪 l n i j
  by_cases h : l = i
  · subst h
    exact w912420 𝒪 l n j
  · exact w094645 𝒪 h n j

end w439130.w843312

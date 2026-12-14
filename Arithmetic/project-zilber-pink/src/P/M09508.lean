import P.M13985
import P.M07441

set_option autoImplicit false
noncomputable section
namespace w228282.v542856
open Matrix Complex w810138 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {n M k m : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))}

theorem w594174 : w769232 (1 : v460876 (g + r) ℤ) = 1 :=
  Matrix.submatrix_one _ (Sum.map_injective.2 ⟨Fin.castAdd_injective _ _, Fin.castAdd_injective _ _⟩)
def hat (H : v405338) (Γ : Subgroup (w467740 g)) (r : ℕ) : Subgroup (w467740 (g + r)) where
  carrier := {γ | w419489 γ ∧ ∃ γ₀ ∈ Γ, γ₀.1 = w769232 γ.1}
  one_mem' := ⟨w419489.v122109, 1, Γ.one_mem, w594174.symm⟩
  mul_mem' := by
    rintro γ δ ⟨a, γ₀, x, e⟩ ⟨b, δ₀, y, e'⟩
    exact ⟨w419489.mul a b, _, Γ.mul_mem x y, by rw [H.w350752 b a, ← e, ← e']; rfl⟩
  inv_mem' := by
    rintro γ ⟨a, γ₀, x, e⟩
    obtain ⟨δ₀, b, c, d⟩ := H.v989340 (w419489.v308409 a)
    have : δ₀ * γ₀ = 1 := Subtype.ext (by
      rw [show (δ₀ * γ₀).1 = δ₀.1 * γ₀.1 from rfl, e, ← H.w603103 d, ← H.w350752 a (w419489.v308409 a), inv_mul_cancel]
      exact w594174)
    exact ⟨w419489.v308409 a, δ₀, by rw [eq_inv_of_mul_eq_one_left this]; exact Γ.inv_mem x, (H.w603103 d).symm⟩
theorem w357356 (H : v405338) {Γ : Subgroup (w467740 g)} {N : ℕ} (hN : ∀ γ : w467740 g, w217070 N γ.1 1 → γ ∈ Γ) {γ : w467740 (g + r)}
    (p : w419489 γ) (h : w217070 N (w769232 γ.1) 1) : γ ∈ hat H Γ r := by
  obtain ⟨γ₀, b, c, d⟩ := H.v989340 p
  exact ⟨p, γ₀, hN _ (by rwa [← H.w603103 d]), (H.w603103 d).symm⟩
theorem w285446 (H : v405338) {Γ : Subgroup (w467740 g)} {N : ℕ} (w314287 : 0 < N) (hN : ∀ γ : w467740 g, w217070 N γ.1 1 → γ ∈ Γ) :
    w071406 (hat H Γ r) :=
  ⟨fun _ h => h.1, N, w314287, fun γ p h => w357356 H hN p fun i j => by rw [← w594174 (r := r)]; exact h _ _⟩
theorem w601734 (H : v405338) (w841755 : w521616 g (n + 1) M 𝒯) {Γ : Subgroup (w467740 g)} {N : ℕ}
    (hN : ∀ γ : w467740 g, w217070 N γ.1 1 → γ ∈ Γ) (w269440 : N ∣ M) : w457624 g (n + 1) M ≤ hat H Γ (n + 1) := fun δ h =>
  w357356 H hN ((w841755.mem δ).1 h).1 (w047994.w628060 (w269440.mul_left 2)
    ((w841755.w602365 δ h).1.resolve_right fun a => n.succ_ne_zero a.1))

def v138830 (T : w300491 (g + (n + 1))) : Fin g → ℂ := fun i => T (Fin.castAdd _ i) (Fin.natAdd g 0)
theorem w943606 (τ : w300491 g) (V : w772616 g (n + 1) ℝ) (s : w300491 (n + 1)) : v138830 (v749107 τ V s) = w443008 τ fun i => V i 0 := by
  funext i
  simp only [v138830, v749107, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂]
  rfl
theorem w604464 (τ : w300491 g) (V : w772616 g (n + 1) ℝ) (s : w300491 (n + 1)) :
    v749107 τ V s (Fin.natAdd g 0) (Fin.natAdd g 0) = s 0 0 - v703851 τ fun i => V i 0 := by
  have a : ((v708981 V.toRows₂)ᵀ * (w805591 τ * v708981 V)) 0 0 = v703851 τ fun i => V i 0 := rfl
  have b : ((w805591 τ * v708981 V)ᵀ * v708981 V.toRows₂) 0 0 = v703851 τ fun i => V i 0 := dotProduct_comm _ _
  simp only [v749107, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, a, b, smul_eq_mul]
  ring
theorem w232222 (a b : ℂ) : w221971 (a + b) = w221971 a * w221971 b := w047994.w958366 a b
def w785716 (m : ℕ) (f : w300491 g → (Fin g → ℂ) → ℂ) (T : w300491 (g + (n + 1))) : ℂ :=
  f (v918804 T) (v138830 T) * w221971 (m * T (Fin.natAdd g 0) (Fin.natAdd g 0))
theorem w938421 (H : v405338) (f : w300491 g → (Fin g → ℂ) → ℂ) {τ : w300491 g} (hτ : τ ∈ w499241 g) (V : w772616 g (n + 1) ℝ)
    {s : w300491 (n + 1)} (hs : s.IsSymm) : w785716 m f (v749107 τ V s) = w957165 m f τ (fun i => V i 0) * w221971 (m * s 0 0) := by
  rw [w785716, H.w405555 hτ V hs, w943606, w604464, w957165, mul_assoc, ← w232222]
  congr 2; ring
theorem w470722 (m : ℕ) (S : w300491 (n + 1)) : w532367 ((m : ℚ) • single 0 0 1) S = w221971 (m * S 0 0) := by
  have : ((m : ℚ) • single 0 0 1 : w599178 (n + 1) ℚ).map (Rat.cast : ℚ → ℂ) = single 0 0 (m : ℂ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.single_apply]
    split_ifs <;> simp
  rw [w532367, this, trace_single_mul, smul_eq_mul]
theorem w614099 {R : Type} [Field R] (p q : w772616 g (n + 1) R) :
    (qᵀ * J (Fin g) R * p) 0 0 = (fun i => q i 0) ⬝ᵥ J (Fin g) R *ᵥ fun i => p i 0 := by
  rw [Matrix.mul_assoc]; rfl
theorem w319476 (H : v405338) {Γ : Subgroup (w467740 g)} {f : w300491 g → (Fin g → ℂ) → ℂ} (h : w658534 Γ k m (w957165 m f))
    {γ : w467740 (g + (n + 1))} {γ₀ b κ} (d : w070497 γ γ₀ b κ) {τ : w300491 g} (hτ : τ ∈ w499241 g) (V : w772616 g (n + 1) ℝ)
    {s : w300491 (n + 1)} (hs : s.IsSymm) : w785716 m f (v089970 γ.1 (v749107 τ V s)) =
      w957165 m f (v089970 γ₀.1 τ) (toR (v886128 γ₀.1) *ᵥ fun i => V i 0) * w221971 (m * s 0 0) := by
  have a := w047994.w893910 H.w079641 γ₀ hτ
  have w779527 : (fun i => w343542 (w519884 b) i 0) = fun i => ((b i 0 : ℤ) : ℝ) := by funext i; simp [w343542, w519884]
  have e1 : (fun i => (toR (v886128 γ₀.1) * V + w343542 (w519884 b)) i 0) =
      (toR (v886128 γ₀.1) *ᵥ fun i => V i 0) + fun i => ((b i 0 : ℤ) : ℝ) := by rw [← w779527]; rfl
  obtain ⟨x, hx⟩ : ∃ x : ℤ, κ 0 0 = x := by
    have := d.v926915 0 0
    have z : ∀ y : w613553 g → ℚ, y ⬝ᵥ J (Fin g) ℚ *ᵥ y = 0 := fun y => by
      simp [J, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Matrix.neg_mulVec, mul_comm]
    rw [Matrix.sub_apply, Matrix.smul_apply, w614099, z, smul_zero, sub_zero] at this
    exact ⟨_, this⟩
  have e2 : v156606 (v886128 γ₀.1) (w519884 b) κ V 0 0 =
      x - v407895 (fun i => ((b i 0 : ℤ) : ℝ)) (toR (v886128 γ₀.1) *ᵥ fun i => V i 0) := by
    rw [v156606, w601501, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, w614099, w614099, w779527]
    change ((κ 0 0 : ℚ) : ℝ) + (2 : ℝ)⁻¹ * (v407895 (toR (v886128 γ₀.1) *ᵥ fun i => V i 0) _ -
      v407895 _ (toR (v886128 γ₀.1) *ᵥ fun i => V i 0)) = _
    rw [hx, w010805 (fun i => ((b i 0 : ℤ) : ℝ)), Rat.cast_intCast]; ring
  rw [H.w672237 hτ V hs d, w938421 H f a _ (hs.add (w601038 (H.w247196 _ _ d.w419095 V))), e1, h.2.1 _ a _ fun i => b i 0,
    Matrix.add_apply, v708981, Matrix.map_apply, e2, mul_comm (w221971 _), mul_assoc, ← w232222, ← mul_one (w221971 (m * s 0 0)),
    ← show w221971 ((m * x : ℤ) : ℂ) = 1 from w047994.w158689 _, ← w232222, v407895]
  congr 2; push_cast; ring
theorem w847875 (H : v405338) (w177911 : w752158) {Γ : Subgroup (w467740 g)} {f : w300491 g → (Fin g → ℂ) → ℂ} (h : w155963 Γ k m f) :
    w266102 (hat H Γ (n + 1)) k ((m : ℚ) • single 0 0 1) (w785716 m f) := by
  have j := (((w177911 g).2 Γ k m f).1 h).2
  refine ⟨(h.holo.comp (f := fun T : Fin (g + (n + 1)) → Fin (g + (n + 1)) → ℂ =>
    (fun i j => T (Fin.castAdd _ i) (Fin.castAdd _ j), fun i => T (Fin.castAdd _ i) (Fin.natAdd g 0)))
    (by fun_prop) fun T t => t.2).mul (by simp only [w221971, Matrix.of_apply]; fun_prop), ?_, fun T t S s => ?_,
    fun γ p c c0 => ?_⟩
  · rintro γ ⟨p, γ₁, x, e⟩ T t
    obtain ⟨γ₀, b, κ, d⟩ := H.v989340 p
    obtain rfl : γ₁ = γ₀ := Subtype.ext (e.trans (H.w603103 d))
    obtain ⟨τ, hτ, V, s, hs, rfl⟩ := H.rep t
    rw [w319476 H j d hτ V hs, j.1 _ x τ hτ, H.v232785 d, H.w405555 hτ V hs, w938421 H f hτ V hs, mul_assoc]
  · obtain ⟨τ, hτ, V, s', hs, rfl⟩ := H.rep t
    change _ = w532367 _ S * _
    rw [← H.w931863 hτ V hs, w938421 H f hτ V hs, w938421 H f hτ V (hs.add s), w470722, Matrix.add_apply, mul_add, w232222]
    ring
  · obtain ⟨γ₀, b, κ, d⟩ := H.v989340 p
    obtain ⟨C, hC⟩ := j.2.2 γ₀ c c0
    refine ⟨C, fun T t w603763 => ?_⟩
    have p1 : ((v918804 T).map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef := by
      convert w603763.submatrix (Fin.castAdd (n + 1)) using 1
      ext i j; simp [v918804, Matrix.one_apply]
    have p2 := ((H.w894543 g _).1 T t).2.2.1.1 ⟨t.1, by simpa using (PosDef.one.smul c0).add_posSemidef w603763⟩
    obtain ⟨τ, hτ, V, s, hs, rfl⟩ := H.rep t
    rw [H.w405555 hτ V hs] at p1
    rw [H.w335392 hτ V hs] at p2
    have w042049 : 0 < (s 0 0).im := p2.diag_pos (i := 0)
    have w182631 : ‖w221971 (m * s 0 0)‖ ≤ 1 := by
      have : (2 * Real.pi * I * (m * s 0 0)).re = -(2 * Real.pi * (m * (s 0 0).im)) := by simp
      rw [w221971, Complex.norm_exp, this, Real.exp_le_one_iff, neg_nonpos]
      positivity
    rw [w319476 H j d hτ V hs, H.v232785 d, H.w405555 hτ V hs, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) w182631).trans (hC τ hτ p1 _)

def w476852 (j : Fin n) : w570889 (n + 1) := some ⟨(j.succ, j.succ), le_rfl⟩
theorem w743230 {K : Type} [DivisionRing K] (j : Fin n) : (fun i => (v821038 (w476852 j) i : K)) = Pi.single j.succ 1 := by
  funext i
  simp only [v821038, w476852, Option.elim, or_self, Pi.single_apply]
  split_ifs <;> simp
theorem w028982 (j : Fin n) (S : w300491 (n + 1)) : w532367 (v665522 (w476852 j)) S = ex (S j.succ j.succ / 2) := by
  rw [w220157, w743230]; simp
theorem w628672 (S : w300491 r) : w532367 (v665522 none) S = 1 := by
  rw [show v665522 none = (0 : w599178 r ℚ) by ext i j; simp [v665522, v821038], w602249]
theorem w311360 (t : ℂ) : (t • single 0 0 1 : w300491 (n + 1)).IsSymm :=
  Matrix.IsSymm.smul (by rw [Matrix.IsSymm, transpose_single]) t
theorem w422106 (w177911 : w752158) {p : w167165 g n} (h : p ∈ v003294 g n) : ∃ v, p.2.1 = w443008 p.1 v ∧
    v458770 p = v749107 p.1 (w321856 n v) (w553964 p.2.2 + v703851 p.1 v • single 0 0 1) ∧ (w553964 p.2.2 + v703851 p.1 v • single 0 0 1).IsSymm := by
  obtain ⟨τ, z, y⟩ := p
  obtain ⟨v, rfl⟩ := ((w177911 g).1 τ h.1).1 z
  exact ⟨v, rfl, w120287 τ v y, (isSymm_diagonal _).add (w311360 _)⟩
theorem w952027 (H : v405338) (w177911 : w752158) {p : w167165 g n} (h : p ∈ v003294 g n) : v458770 p ∈ w982834 g (n + 1) ∧ v918804 (v458770 p) = p.1 := by
  obtain ⟨v, -, e, s⟩ := w422106 w177911 h
  rw [e]; exact ⟨H.v509008 h.1 _ s, H.w405555 h.1 _ s⟩
theorem w784047 (H : v405338) (w747348 : w971503) (w177911 : w752158) {p : w167165 g n} (h : p ∈ v003294 g n) (x : w529675 g M) (j : Fin n) :
    co M (v458770 p) (w476852 j, x) = w814753 M p.1 x * p.2.2 j := by
  obtain ⟨v, -, e, s⟩ := w422106 w177911 h
  have t0 := H.v509008 h.1 (0 : w772616 g (n + 1) ℝ) isSymm_zero
  have w085608 := (w210605 (M := M) w747348 t0 (none, x)).symm.trans (w521492 w747348 t0 x)
  rw [w628672, mul_one, H.w760713 h.1 _ isSymm_zero, H.w405555 h.1 _ isSymm_zero, Matrix.zero_mulVec] at w085608
  have z : w321856 n v *ᵥ Pi.single j.succ 1 = 0 := by funext i; simp [w321856]
  have w : (w553964 p.2.2 + v703851 p.1 v • single 0 0 1 : w300491 (n + 1)) j.succ j.succ = log (p.2.2 j) / (Real.pi * I) := by
    simp [w553964, (Fin.succ_ne_zero j).symm]
  rw [e, w210605 w747348 (H.v509008 h.1 _ s), H.w405555 h.1 _ s, H.w760713 h.1 _ s, H.w335392 h.1 _ s, w743230, z, w028982, w, w085608]
  congr 1
  rw [ex]
  refine Eq.trans (congrArg exp ?_) (exp_log (h.2 j))
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
theorem w746655 (H : v405338) (w177911 : w752158) (f : w300491 g → (Fin g → ℂ) → ℂ) {p : w167165 g n} (h : p ∈ v003294 g n) :
    w785716 m f (v458770 p) = f p.1 p.2.1 := by
  obtain ⟨v, a, e, s⟩ := w422106 w177911 h
  have w : (w553964 p.2.2 + v703851 p.1 v • single 0 0 1 : w300491 (n + 1)) 0 0 = v703851 p.1 v := by simp [w553964]
  rw [e, w938421 H f h.1 _ s, w, a]
  change w957165 m f p.1 v * _ = _
  rw [w957165, mul_assoc, ← w232222, neg_add_cancel]; simp [w221971]
theorem w466573 {S : w300491 (n + 1)} (h : S ∈ w821985 ℂ (w087680 n)) : ∃ t : ℂ, S = t • single 0 0 1 := by
  refine (Submodule.mem_span_singleton.1 ((Submodule.span_le (p := Submodule.span ℂ {single 0 0 1})).2 ?_ h)).imp
    fun _ => Eq.symm
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hA
  refine Submodule.mem_span_singleton.2 ⟨q, Matrix.ext fun i j => ?_⟩
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.single_apply]
  split_ifs <;> simp

theorem w811960 (H : v405338) (st : w468293) (w743280 : w008834) (w747348 : w971503) (w959335 : w588623) (w914363 : w665054) (w177911 : w752158) (G : w767388 g M c 𝒯)
    (w841755 : w521616 g (n + 1) M 𝒯) (D : v974137 g (n + 1) M (w087680 n)) {Γ : Subgroup (w467740 g)} {N : ℕ} (w314287 : 0 < N)
    (hN : ∀ γ : w467740 g, w217070 N γ.1 1 → γ ∈ Γ) (w269440 : N ∣ M) {Φ : w167165 g n → ℂ} (h : Φ ∈ w702185 Γ n) :
    F.v556251 (v003294 g n) (F.w357546 fun p => D.θ (v458770 p)) {p ∈ v003294 g n | Φ p = 0} := by
  obtain ⟨k, m, s, f, hf, rfl⟩ := h
  obtain ⟨A, hA⟩ : ∃ A, ∀ α ∈ s, ∀ j, α j ≤ A := ⟨∑ α ∈ s, ∑ j, α j, fun α a j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun α : Fin n → ℕ => ∑ j, α j) (fun _ _ => Nat.zero_le _) a)⟩
  obtain ⟨e, e0, w574703⟩ := wt H st G.w441847 (θ := co (r := n + 1) M) fun T t x => w521492 w747348 t x
  refine w185545 (fun _ h => h.1) fun p hp w951349 => ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ((H.a2 g M 𝒯 G.w441847).2.2.2.1 p.1 hp.1)
  obtain ⟨Ψ, w381964, w⟩ : ∃ Ψ : w300491 (g + (n + 1)) → ℂ, (∀ T, Ψ T = ∑ α ∈ s, w785716 m (f α) T *
      ∏ j, co M T (w476852 j, x) ^ α j * co M T (none, x) ^ (A - α j)) ∧ Ψ ∈ w930344 g M (2 * k + n * A) Set.univ := by
    refine ⟨∑ α ∈ s, w785716 m (f α) * ∏ j, (fun T => co M T (w476852 j, x)) ^ α j * (fun T => co M T (none, x)) ^ (A - α j),
      fun T => by simp, Submodule.sum_mem _ fun α a => ?_⟩
    have := (w988544 H G (w285446 H w314287 hN) (w847875 H w177911 (hf α a))).mul (w371044.v227210 Finset.univ fun j =>
      ((w157521 H w747348 G w841755 (w476852 j, x)).pow (α j)).mul ((w157521 H w747348 G w841755 (none, x)).pow (A - α j)))
    rw [show ∑ j, (α j * 1 + (A - α j) * 1) = n * A by simp [hA α a]] at this
    exact this.v460018 trivial
  have sc : ∀ (t : ℂ) (α : Fin n → ℕ), α ∈ s → ∀ (y : Fin n → ℂ) (u : ℂ),
      ∏ j, (t * y j) ^ α j * (t * u) ^ (A - α j) = t ^ (n * A) * ∏ j, y j ^ α j * u ^ (A - α j) := fun t α a y u => by
    rw [mul_comm n, pow_mul, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (hA α a j)]
  have c1 := w857241 w747348 w959335 G w841755 (w508862 w520105 (d := 0) w e) fun T t T' t' u hu => by
    obtain ⟨y, hy⟩ := (w841755.off T' t').2 none
    obtain ⟨δ, a, rfl⟩ := w841755.sep T t T' t' ⟨u, fun z => hy (by rw [hu, z, zero_smul]; rfl), hu⟩
    have w456038 : Ψ (v089970 δ.1 T) = (den δ.1 T).det ^ k * u ^ (n * A) * Ψ T := by
      rw [w381964, w381964, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α b => ?_
      simp only [hu, Pi.smul_apply, smul_eq_mul]
      rw [sc u α b, (w847875 H w177911 (hf α b)).inv δ (w601734 H w841755 hN w269440 a) T t]; ring
    rw [Pi.pow_apply, Pi.pow_apply, w456038, mul_pow, mul_pow, ← pow_mul, mul_comm k, pow_mul,
      ← w574703 δ ((w841755.mem δ).1 a).1 ((w841755.mem δ).1 a).2 T t u hu]
    ring
  have q := ((w914363 g _ M c 𝒯 G _ D).2.1 ⊤).2.1 {T ∈ w982834 g (n + 1) | (Ψ ^ e) T = 0}
  rw [Subfield.coe_top] at q
  have c2 := v105279 (σ := v458770) (fun p h => (w952027 H w177911 h).1) (q.2 ⟨c1, fun T t => by
    rw [(((w743280 g _).2.2 T t.1).2.2.2.2.2 _ D.symm).2.2.2]
    rintro _ ⟨S, hS, rfl⟩
    obtain ⟨u, rfl⟩ := w466573 hS
    have w456038 : Ψ (T + v394629 g (u • single 0 0 1)) =
        w532367 (r := n + 1) ((m : ℚ) • single 0 0 1) (u • single 0 0 1) * Ψ T := by
      have a : ∀ j, co M (T + v394629 g (u • single 0 0 1)) (w476852 j, x) = co M T (w476852 j, x) := fun j => by
        rw [(w157521 H w747348 G w841755 (w476852 j, x)).idx T t.1 _ (w311360 u), w028982]
        simp [ex, (Fin.succ_ne_zero j).symm]
      have b : co M (T + v394629 g (u • single 0 0 1)) (none, x) = co M T (none, x) := by
        rw [(w157521 H w747348 G w841755 (none, x)).idx T t.1 _ (w311360 u), w628672, one_mul]
      rw [w381964, w381964, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α y => ?_
      simp only [a, b]
      rw [(w847875 H w177911 (hf α y)).index T t.1 _ (w311360 u), mul_assoc]; rfl
    refine ⟨(H.w255345 t.1 (w311360 u)).1, ?_⟩
    rw [Pi.pow_apply, w456038, mul_pow]
    exact mul_eq_zero_of_right _ t.2⟩)
  have ev : ∀ p ∈ v003294 g n, Ψ (v458770 p) = w814753 M p.1 x ^ (n * A) * ∑ α ∈ s, f α p.1 p.2.1 * ∏ j, p.2.2 j ^ α j :=
    fun p h => by
      rw [w381964, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α a => ?_
      have := sc (w814753 M p.1 x) α a p.2.2 1
      simp only [mul_one, one_pow] at this
      simp only [w784047 H w747348 w177911 h, w521492 w747348 (w952027 H w177911 h).1, (w952027 H w177911 h).2]
      rw [this, w746655 H w177911 _ h]; ring
  obtain ⟨φ, a, b, d⟩ := w756166 c2 hp fun z => w951349 ⟨hp, by
    have := z.2.2
    rw [Pi.pow_apply, ev p hp] at this
    exact (mul_eq_zero.1 (pow_eq_zero_iff e0.ne' |>.1 this)).resolve_left (pow_ne_zero _ hx)⟩
  refine ⟨φ, a, fun t ht => b t ⟨ht.1, (w952027 H w177911 ht.1).1, ?_⟩, d⟩
  have z : ∑ α ∈ s, f α t.1 t.2.1 * ∏ j, t.2.2 j ^ α j = 0 := ht.2
  rw [Pi.pow_apply, ev t ht.1, z, mul_zero, zero_pow e0.ne']

end w228282.v542856

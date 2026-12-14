module
public import P.M88451

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w827218

open MvPolynomial w439130.V.w618655

def clear {σ : Type} {m : ℕ} (f : MvPolynomial σ ℤ) (p : σ → Polynomial (MvPolynomial (Fin m) ℤ))
    (Δ : MvPolynomial (Fin m) ℤ) (d : ℕ) : Polynomial (MvPolynomial (Fin m) ℤ) :=
  ∑ a ∈ f.support, ((f.coeff a : ℤ) : Polynomial (MvPolynomial (Fin m) ℤ)) * (∏ i ∈ a.support, p i ^ a i) *
    Polynomial.C Δ ^ (d - a.sum fun _ e => e)

def w161083 {m : ℕ} (Q g : Polynomial (MvPolynomial (Fin m) ℤ)) (Δ : MvPolynomial (Fin m) ℤ) (d : ℕ) :
    Polynomial (MvPolynomial (Fin m) ℤ) :=
  ∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.C (Q.coeff i) * g ^ i * Polynomial.C Δ ^ (d - i)

section Clear
variable {S : Type} [CommRing S] {m : ℕ}

theorem w681122 {σ : Type} (f : MvPolynomial σ ℤ) (p : σ → Polynomial (MvPolynomial (Fin m) ℤ))
    (Δ : MvPolynomial (Fin m) ℤ) {d : ℕ} (hd : f.totalDegree ≤ d) (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S)
    (D : Sˣ) (hD : ψ Δ = D) :
    (clear f p Δ d).eval₂ ψ y = D ^ d * aeval (fun i => (D⁻¹ : Sˣ).1 * (p i).eval₂ ψ y) f := by
  rw [clear, Polynomial.eval₂_finset_sum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hk : (a.sum fun _ e => e) ≤ d := (le_totalDegree ha).trans hd
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
  have hu : ((D : S) * (D⁻¹ : Sˣ).1) ^ (a.sum fun _ e => e) = 1 := by rw [Units.mul_inv, one_pow]
  have hc : ∀ c : ℤ, (c : Polynomial (MvPolynomial (Fin m) ℤ)).eval₂ ψ y = c := fun c => by
    rw [← Polynomial.coe_eval₂RingHom, map_intCast]
  simp only [Polynomial.eval₂_mul, hc, Polynomial.eval₂_finset_prod, Polynomial.eval₂_pow,
    Polynomial.eval₂_C, hD, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, algebraMap_int_eq,
    eq_intCast]
  rw [he, Nat.add_sub_cancel_left, pow_add]
  change _ = _ * (_ * ((D⁻¹ : Sˣ).1 ^ (a.sum fun _ e => e) * _))
  linear_combination (-((f.coeff a : S) * (∏ i ∈ a.support, (p i).eval₂ ψ y ^ a i) * (D : S) ^ e)) * hu

theorem w014644 (Q g : Polynomial (MvPolynomial (Fin m) ℤ)) (Δ : MvPolynomial (Fin m) ℤ) {d : ℕ}
    (hd : Q.natDegree ≤ d) (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S) (D : Sˣ) (hD : ψ Δ = D) :
    (w161083 Q g Δ d).eval₂ ψ y = D ^ d * Q.eval₂ ψ ((D⁻¹ : Sˣ).1 * g.eval₂ ψ y) := by
  rw [w161083, Polynomial.eval₂_finset_sum, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hk : i ≤ d := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hd
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
  have hu : ((D : S) * (D⁻¹ : Sˣ).1) ^ i = 1 := by rw [Units.mul_inv, one_pow]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, hD]
  rw [he, Nat.add_sub_cancel_left, pow_add, mul_pow]
  linear_combination (-(ψ (Q.coeff i) * g.eval₂ ψ y ^ i * (D : S) ^ e)) * hu

end Clear

theorem w197783 {ι α β : Type} {m : ℕ} {S : Type} [CommRing S] (ρ : ℕ) (θ : α → ι) (u : β → ι)
    (p : Option ι → Polynomial (MvPolynomial (Fin m) ℤ)) (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S)
    (q : β × α × α) : (w335257 ρ θ u p q).eval₂ ψ y = w335257 ρ θ u (fun o => (p o).eval₂ ψ y) q := by
  simp [w335257, Polynomial.eval₂_mul, Polynomial.eval₂_pow]

theorem w638308 {ι α β : Type} {S : Type} [CommRing S] (ρ : ℕ) (θ : α → ι) (u : β → ι) (c : S)
    (x : Option ι → S) (q : β × α × α) : w335257 ρ θ u (fun o => c * x o) q = c ^ (ρ + 3) * w335257 ρ θ u x q := by
  simp only [w335257]; ring

section Model
variable {ι α β γ K L : Type} [Fintype α] [Fintype β] [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} {T : L}

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) (hg : g ≤ g') : v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem w069882 {σ : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (h : w596923 g P)
    (hg : g ≤ g') : w596923 g' P :=
  ⟨h.1.trans hg, fun k => w586498 (h.2 k) hg⟩

theorem v827334.w121209 (M : v827334 s ρ w θ u v T n) : aeval (w382262 M.ℓ ρ θ u (w223371 T w)) M.Δ ≠ 0 := by
  intro h0
  apply M.ne_zero.2.2.1
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [map_zero]
  apply M.indep
  rw [map_zero, ← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap, h0]

theorem v827334.w395525 (M : v827334 s ρ w θ u v T n) {P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)}
    (hP : P.eval₂ (aeval (w382262 M.ℓ ρ θ u (w223371 T w))).toRingHom M.y = 0) {S : Type} [CommRing S]
    (t : Fin (n + 2) → S) (y : S) (hF : M.F.eval₂ (aeval t).toRingHom y = 0) :
    P.eval₂ (aeval t).toRingHom y = 0 := by
  obtain ⟨Q, rfl⟩ := (M.minimal P).1 hP
  rw [Polynomial.eval₂_mul, hF, zero_mul]

theorem w437491 {S : Type} [CommRing S] {m : ℕ} (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S) (c : ℤ) :
    (c : Polynomial (MvPolynomial (Fin m) ℤ)).eval₂ ψ y = c := by
  rw [← Polynomial.coe_eval₂RingHom, map_intCast]

theorem v827334.v185921 (M : v827334 s ρ w θ u v T n)
    (hΔ : M.Δ.coeff (Finsupp.single 0 M.Δ.totalDegree) ≠ 0) {s₁ s' : ℕ} (c : w838412 s₁ M) (hs : s ≤ s') (hs₁ : s₁ ≤ s') :
    Nonempty (v717034 s' ρ w θ u v n) := by
  classical
  let w764856 : Lˣ := Units.mk0 _ M.w121209
  have hDL : (aeval (w382262 M.ℓ ρ θ u (w223371 T w))).toRingHom M.Δ = w764856 := rfl
  have hinv : ∀ a : L, (w764856⁻¹ : Lˣ).1 * (aeval (w382262 M.ℓ ρ θ u (w223371 T w)) M.Δ * a) = a := fun a => by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ M.w121209]
  have w157548 : ∀ a : L, (w764856⁻¹ : Lˣ).1 * a = a / aeval (w382262 M.ℓ ρ θ u (w223371 T w)) M.Δ := fun a => by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_inv_mul]
  have hnum : ∀ o, (w764856⁻¹ : Lˣ).1 * (M.num o).eval₂ (aeval (w382262 M.ℓ ρ θ u (w223371 T w))).toRingHom M.y = w223371 T w o := fun o => by
    rw [M.w488365, hinv]
  obtain ⟨hs1, hF, w777573, w700263, hℓ, hoff, -, -, -, -⟩ := M.size
  refine ⟨{
    wt := M.wt
    F := M.F
    Δ := M.Δ
    num := M.num
    ℓ := M.ℓ
    lead := M.lead
    N := M.N
    w083519 := M.w083519
    eqn := M.eqn
    base := M.base
    product := M.product
    rel := c.rel
    res := c.res
    off := M.off
    size := ⟨hs1.trans hs, w069882 hF hs, w586498 w777573 hs, fun o => w069882 (w700263 o) hs,
      fun j q => (hℓ j q).trans hs, w586498 c.size hs₁, w586498 hoff hs⟩
    ne_zero := ⟨M.ne_zero.1, M.ne_zero.2.1, hΔ, c.ne_zero, M.ne_zero.2.2.2⟩
    monic := M.monic
    homogeneous := M.homogeneous
    separable := M.separable
    point := ?_
    smooth := c.smooth
    w069986 := M.w069986 }⟩
  obtain ⟨i, j, a, k, ha⟩ := M.unit
  refine ⟨i, j, fun S _ t y D hD w298432 => ?_⟩
  intro x z
  have w868476 : (aeval t).toRingHom M.Δ = D := hD
  have hu : (D : S) * (D⁻¹ : Sˣ).1 = 1 := Units.mul_inv D
  have hX : ∀ w403562, (aeval t).toRingHom (X w403562 : MvPolynomial (Fin (n + 2)) ℤ) = t w403562 := fun w403562 => aeval_X t w403562
  have w430777 : ∀ w403562, (aeval (w382262 M.ℓ ρ θ u (w223371 T w))).toRingHom (X w403562 : MvPolynomial (Fin (n + 2)) ℤ) = w382262 M.ℓ ρ θ u (w223371 T w) w403562 := fun w403562 => aeval_X _ w403562
  have w701094 : (aeval (w382262 M.ℓ ρ θ u (w223371 T w))).toRingHom M.Δ = aeval (w382262 M.ℓ ρ θ u (w223371 T w)) M.Δ := rfl
  have tr : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ), P.eval₂ (aeval (w382262 M.ℓ ρ θ u (w223371 T w))).toRingHom M.y = 0 →
      P.eval₂ (aeval t).toRingHom y = 0 := fun P hP => M.w395525 hP t y w298432
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    have hL := w681122 f (fun i => M.num (some i)) M.Δ le_rfl (aeval (w382262 M.ℓ ρ θ u (w223371 T w))).toRingHom M.y w764856 hDL
    have hx : (fun i => (w764856⁻¹ : Lˣ).1 * (M.num (some i)).eval₂ (aeval (w382262 M.ℓ ρ θ u (w223371 T w))).toRingHom M.y) =
        algebraMap K L ∘ w := funext fun i => hnum _
    rw [hx, MvPolynomial.aeval_algebraMap_apply, hf, map_zero, mul_zero] at hL
    have hS := w681122 f (fun i => M.num (some i)) M.Δ le_rfl (aeval t).toRingHom y D w868476
    rw [tr _ hL] at hS
    exact ((D.isUnit.pow _).mul_right_eq_zero).mp hS.symm
  · have hL : (a * M.num none * M.num (some (u i)) * M.num (some (v j)) -
        Polynomial.C M.Δ ^ (k + 3)).eval₂ (aeval (w382262 M.ℓ ρ θ u (w223371 T w))).toRingHom M.y = 0 := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, M.w488365, w701094]
      linear_combination (aeval (w382262 M.ℓ ρ θ u (w223371 T w)) M.Δ) ^ 3 * ha
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, w868476] at hS
    have hu' : ((D : S) * (D⁻¹ : Sˣ).1) ^ (k + 3) = 1 := by rw [hu, one_pow]
    have h1 : x none * x (some (u i)) * x (some (v j)) * (a.eval₂ (aeval t).toRingHom y * (D⁻¹ : Sˣ).1 ^ k) = 1 := by
      simp only [x]
      linear_combination (D⁻¹ : Sˣ).1 ^ (k + 3) * hS + hu'
    exact ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  · intro w403562
    have hL : ((∑ q, ((M.ℓ w403562 q : ℤ) : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) * w335257 ρ θ u M.num q) -
        Polynomial.C (M.Δ ^ (ρ + 3) * X w403562)).eval₂ (aeval (w382262 M.ℓ ρ θ u (w223371 T w))).toRingHom M.y = 0 := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, w437491,
        Polynomial.eval₂_C, w197783, M.w488365, w638308]
      simp only [map_mul, map_pow, w701094, w430777]
      simp only [w382262]
      rw [sub_eq_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, w437491,
      Polynomial.eval₂_C, Polynomial.eval₂_pow, w197783, map_mul, map_pow, w868476, hX] at hS
    have hsum : (∑ q, (M.ℓ w403562 q : S) * w335257 ρ θ u x q) = (D⁻¹ : Sˣ).1 ^ (ρ + 3) *
        ∑ q, (M.ℓ w403562 q : S) * w335257 ρ θ u (fun o => (M.num o).eval₂ (aeval t).toRingHom y) q := by
      simp only [x, w638308, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    have h2 : (∑ q, (M.ℓ w403562 q : S) * w335257 ρ θ u (fun o => (M.num o).eval₂ (aeval t).toRingHom y) q) =
        (D : S) ^ (ρ + 3) * t w403562 := sub_eq_zero.mp hS
    rw [hsum, h2, ← mul_assoc, ← mul_pow, mul_comm ((D⁻¹ : Sˣ).1), hu, one_pow, one_mul]
  · funext w403562
    have hL : (M.w083519 (M.base w403562) - Polynomial.C (M.Δ * X w403562)).eval₂ (aeval (w382262 M.ℓ ρ θ u (w223371 T w))).toRingHom M.y = 0 := by
      rw [Polynomial.eval₂_sub, M.w964081.1 w403562, Polynomial.eval₂_C]
      simp only [map_mul, w701094, w430777, sub_self]
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, map_mul, w868476, hX] at hS
    show (D⁻¹ : Sˣ).1 * _ = t w403562
    linear_combination (D⁻¹ : Sˣ).1 * hS + t w403562 * hu
  · intro q
    have hL : (Polynomial.C (M.Δ ^ (ρ + 2)) * M.w083519 (M.product q) -
        (M.lead : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) * w335257 ρ θ u M.num q).eval₂
          (aeval (w382262 M.ℓ ρ θ u (w223371 T w))).toRingHom M.y = 0 := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, M.w964081.2 q,
        Polynomial.eval₂_natCast, w197783, M.w488365, w638308]
      simp only [map_pow, w701094]
      ring
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_natCast,
      Polynomial.eval₂_pow, w197783, map_pow, w868476] at hS
    have hu' : ((D⁻¹ : Sˣ).1 * (D : S)) ^ (ρ + 2) = 1 := by rw [Units.inv_mul, one_pow]
    simp only [z, x, w638308]
    linear_combination (-((D⁻¹ : Sˣ).1 * (M.w083519 (M.product q)).eval₂ (aeval t).toRingHom y)) * hu' +
      (D⁻¹ : Sˣ).1 ^ (ρ + 3) * hS
  · intro r
    have hL := w681122 (c.rel r) M.w083519 M.Δ le_rfl (aeval (w382262 M.ℓ ρ θ u (w223371 T w))).toRingHom M.y w764856 hDL
    have w573381 : (fun k => (w764856⁻¹ : Lˣ).1 * (M.w083519 k).eval₂ (aeval (w382262 M.ℓ ρ θ u (w223371 T w))).toRingHom M.y) = M.v080867 :=
      funext fun k => w157548 _
    rw [w573381, c.w018069 r, mul_zero] at hL
    have hS := w681122 (c.rel r) M.w083519 M.Δ le_rfl (aeval t).toRingHom y D w868476
    rw [tr _ hL] at hS
    exact ((D.isUnit.pow _).mul_right_eq_zero).mp hS.symm
  · intro w219224
    have hL := w014644 (M.eqn w219224) (M.w083519 w219224) M.Δ le_rfl (aeval (w382262 M.ℓ ρ θ u (w223371 T w))).toRingHom M.y w764856 hDL
    rw [w157548, M.w275331 w219224, mul_zero] at hL
    have hS := w014644 (M.eqn w219224) (M.w083519 w219224) M.Δ le_rfl (aeval t).toRingHom y D w868476
    rw [tr _ hL] at hS
    exact ((D.isUnit.pow _).mul_right_eq_zero).mp hS.symm

theorem w590140 {E : w198150} {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ} (h : E.w889322 g w) (hg : g ≤ g') :
    E.w889322 g' w := by
  refine ⟨h.1.trans hg, h.2.1.trans hg, fun l => ?_⟩
  obtain ⟨H, hH, hb, hz⟩ := h.2.2 l
  exact ⟨H, hH, w586498 hb hg, hz⟩

theorem w490825 (cone : w183419) (model : w795571) (shape : w888031)
    (cert : w265599) : w827218 := by
  intro w874694 G G' w513829 hT E s ρ ι α β γ _ _ _ _ w θ u v T w977455 hcard hy ha hu w573381
  have hG : w767388 G := w513829.1
  obtain ⟨L, _, _, _, X, n, hX, ⟨C⟩⟩ := cone G hG hT E s ρ ι α β w θ u T w977455 hcard hy ha hu
  have hs₀ : s ≤ G^[99 ^ 2] s := hG.w016201 _ _
  obtain ⟨M⟩ := model G hG hT E (G^[99 ^ 2] s) ρ n ι α β γ L w θ u v X (w590140 w977455 hs₀)
    (hcard.trans hs₀) hu w573381 hX C
  obtain ⟨M', w353262⟩ := shape G hG _ ρ n ι α β γ E.K L w θ u v X M
  obtain ⟨c⟩ := cert w874694 G hG hT _ ρ n ι α β γ E.K L w θ u v X M' w353262
  have hb : ∀ m ≤ 4 * 99 ^ 2, G^[m] s ≤ G' s := fun m hm =>
    (hG.w324033 hm le_rfl).trans ((hG.w519721 (le_trans (by norm_num)
      ((hG.w001703 s).trans (hG.w324033 (by norm_num) le_rfl)))).trans (by simpa using w513829.2 s))
  have h4 : G^[99 ^ 2] (G^[99 ^ 2] (G^[99 ^ 2] (G^[99 ^ 2] s))) = G^[4 * 99 ^ 2] s := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
    ring_nf
  have h3 : G^[99 ^ 2] (G^[99 ^ 2] (G^[99 ^ 2] s)) = G^[3 * 99 ^ 2] s := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    ring_nf
  exact ⟨n, M'.v185921 w353262 c (h3.trans_le (hb _ (by norm_num))) (h4.trans_le (hb _ le_rfl))⟩

end Model

end w439130.w611278.w960669.w827218

import P.M86950
import P.M03567
import P.M67728
set_option autoImplicit false

namespace w858682.w114293
open Matrix NumberField MvPolynomial w955610 E291425 w456828 Height Sum w439130 w439130.V w439130.V.w618655 w439130.w906888 w439130.w906888.w487073
open Fintype (card)
open Module (finrank)
open w901613 (w168457 w406690 w783478 v778051)
noncomputable section
variable {F : Type} [Field F] [NumberField F]

theorem v387518 {ι κ : Type} [Fintype ι] [Fintype κ] {a : ι → F} {b : κ → F} (ha : a ≠ 0) (hb : b ≠ 0) {N : ℕ} (hN : 0 < N)
    (hi : ∀ (v : InfinitePlace F) i, ∃ k, v (a i) ≤ N * v (b k)) (hf : ∀ (w : FinitePlace F) i, ∃ k, w (a i) ≤ w (b k)) :
    w168457 a ≤ w168457 b + 2 * Real.log N := by
  have f : ∀ w : FinitePlace F, ⨆ i, w (a i) ≤ w ((1 : F) ^ 0) * ⨆ i, w (b i) := fun w => by
    rw [pow_zero, map_one, one_mul]
    exact Real.iSup_le (fun i => (hf w i).elim fun k h => h.trans (le_ciSup (f := fun k => w (b k)) (Finite.bddAbove_range _) k))
      (Real.iSup_nonneg fun _ => apply_nonneg _ _)
  have := w427946 (B := Unit) (κ := Empty) ha hb (fun _ => 1) (fun _ => Empty.elim) (fun _ => ⟨one_ne_zero, (·.elim)⟩) 0
    (fun _ _ => by simp [w473002]) 0 0 N hN (fun v => ⟨(), by
      rw [pow_zero, map_one, one_mul]
      exact Real.iSup_le (fun i => (hi v i).elim fun k h => h.trans (mul_le_mul_of_nonneg_left
        (le_ciSup (f := fun k => v (b k)) (Finite.bddAbove_range _) k) N.cast_nonneg))
        (mul_nonneg N.cast_nonneg (Real.iSup_nonneg fun _ => apply_nonneg _ _))⟩)
    (fun w => ⟨(), (mul_le_of_le_one_left (Real.iSup_nonneg fun _ => apply_nonneg _ _) (w094009 w N)).trans (f w)⟩) ∅ ∅
    (fun _ h => absurd h (Finset.notMem_empty _)) fun w _ => ⟨(), (·.elim), f w⟩
  rw [w168457, w168457, div_add' _ _ _ (v778051 F).ne']
  refine div_le_div_of_nonneg_right ?_ (v778051 F).le
  simp only [Nat.cast_zero, zero_mul, add_zero] at this
  linarith
theorem w586131 {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] {x : α → ι → F} (h : ∀ a, x a ≠ 0) :
    w168457 (fun I : α → ι => ∏ a, x a (I a)) = ∑ a, w168457 (x a) := by
  simp only [w168457]
  rw [← Finset.sum_div, logHeight_fun_prod_eq (ι := fun _ => ι) h]
theorem w979629 {R : Type} [CommRing R] {r m : ℕ} (C : Matrix (Fin m → Fin r) (Fin m → Fin r) R) (w : Fin m → Fin 2 × Fin r → Fin r → R) :
    (C.det ^ 2 ^ m) ^ (2 * r) * (∏ l, ∏ h : Fin 2, (of fun i => w l (h, i)).det) ^ (2 * r) ^ m =
      (∏ H : Fin m → Fin 2, (of fun I : Fin m → Fin r => C *ᵥ fun J => ∏ l, w l (H l, I l) (J l)).det) ^ (2 * r) := by
  have e : (∏ l, ∏ h : Fin 2, (of fun i => w l (h, i)).det) ^ (2 * r) ^ m =
      (∏ H : Fin m → Fin 2, (of fun I J : Fin m → Fin r => ∏ l, w l (H l, I l) (J l)).det) ^ (2 * r) := by
    rw [mul_pow, pow_mul, ← w740347.w725573.w550744, pow_right_comm, pow_mul', ← Finset.prod_pow, ← Finset.prod_pow _ r]
    exact congrArg (· ^ 2) (Finset.prod_congr rfl fun H _ => (w740347.w725573.v622392 m fun l => of fun i => w l (H l, i)).symm)
  rw [e, ← mul_pow, show C.det ^ 2 ^ m = ∏ _H : Fin m → Fin 2, C.det by simp, ← Finset.prod_mul_distrib]
  refine congrArg (· ^ _) (Finset.prod_congr rfl fun H _ => ?_)
  rw [mul_comm, ← det_transpose C, ← det_mul]
  exact congrArg det (Matrix.ext fun I K => by simp [mul_apply, mulVec, dotProduct, mul_comm])
theorem w375192 {r m : ℕ} (hr : 0 < r) (C : Matrix (Fin m → Fin r) (Fin m → Fin r) F) (w : Fin m → Fin 2 × Fin r → Fin r → F)
    (π : Fin m → Equiv.Perm (Fin 2 × Fin r)) (Θ : ℝ) (hC : C.det ≠ 0) (hw : ∀ l h, (of fun i => w l (h, i)).det ≠ 0)
    (hΘ : ∀ i : Fin m → Fin 2 × Fin r, w168457 (C *ᵥ fun J => ∏ l, w l (i l) (J l)) ≤ Θ) :
    ∑ l, w168457 ![∏ h : Fin 2, (of fun i => w l (h, i)).det, ∏ h : Fin 2, (of fun i => w l (π l (h, i))).det] ≤ 2 * r * (Θ + m * r) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have h0 : ∀ l p, ∃ j, w l p j ≠ 0 := fun l p => not_forall.1 fun e => hw l p.1 (det_eq_zero_of_row_eq_zero p.2 e)
  choose j hj using h0
  obtain ⟨ρ, w575353, r1⟩ : ∃ ρ : Fin m → Fin 2 → Equiv.Perm (Fin 2 × Fin r), (∀ l, ρ l 0 = 1) ∧ ∀ l, ρ l 1 = π l :=
    ⟨fun l => ![1, π l], fun _ => rfl, fun _ => rfl⟩
  let d : Fin m → Fin 2 → F := fun l a => ∏ h : Fin 2, (of fun i => w l (ρ l a (h, i))).det
  have d0 : ∀ l, d l 0 ≠ 0 := fun l => Finset.prod_ne_zero_iff.2 fun h _ => by rw [w575353]; exact hw l h
  let b : (Fin m → Fin 2 × Fin r) → (Fin m → Fin r) → F := fun i => C *ᵥ fun J => ∏ l, w l (i l) (J l)
  have w277002 : ∀ i, b i ≠ 0 := fun i e => Finset.prod_ne_zero_iff.2 (fun l _ => hj l (i l))
    (congrFun (eq_zero_of_mulVec_eq_zero hC e) fun l => j l (i l))
  choose k hk using fun i => Function.ne_iff.1 (w277002 i)
  let e : (Fin m → Fin 2) → (Fin m → Fin 2) × (Fin m → Fin r) ≃ (Fin m → Fin 2 × Fin r) := fun A =>
    (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Fin 2) fun _ => Fin r).symm.trans (Equiv.piCongrRight fun l => ρ l (A l))
  let z : (Fin m → Fin 2) → F := fun A => ∏ H, (of fun I => b (e A (H, I))).det
  have w586492 := pow_ne_zero (2 * r) (pow_ne_zero (2 ^ m) hC)
  have h3 : (C.det ^ 2 ^ m) ^ (2 * r) • (fun A : Fin m → Fin 2 => ∏ l, d l (A l)) ^ (2 * r) ^ m = z ^ (2 * r) :=
    _root_.funext fun A => w979629 C fun l p => w l (ρ l (A l) p)
  have h4 := congrArg w168457 h3
  rw [w406690 _ w586492, w783478, w783478, w586131 fun l e => d0 l (congrFun e 0)] at h4
  have h5 := v387518 (a := z) (b := fun J : _ → _ => ∏ i, b i (J i)) (N := (card (Fin m → Fin r) ^ card (Fin m → Fin r)) ^ card (Fin m → Fin 2))
    (fun q => mul_ne_zero w586492 (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => d0 l))
      ((congrFun h3 0).trans (by rw [q]; exact zero_pow (by omega))))
    (fun q => Finset.prod_ne_zero_iff.2 (fun i _ => hk i) (congrFun q k)) (pow_pos (pow_pos Fintype.card_pos _) _)
    (fun v A => by rw [Nat.cast_pow]; exact v807956 v.1 (w272342 v.1) b (e A))
    fun v A => (v807956 v.1 (w974497 v) b (e A)).imp fun J h => h.trans_eq (by rw [one_pow, one_mul]; rfl)
  have w911673 := Finset.sum_le_card_nsmul .univ (fun i => w168457 (b i)) Θ fun i _ => hΘ i
  rw [w586131 w277002] at h5
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_ofNat, Real.log_pow, mul_pow] at h4 h5 w911673
  have r' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h7 := mul_le_mul_of_nonneg_left (w553964 r') (by positivity : (0 : ℝ) ≤ 2 ^ m * r ^ m * m)
  refine le_of_eq_of_le (Finset.sum_congr rfl fun l _ => congrArg w168457 (_root_.funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))
    (le_of_mul_le_mul_left (h4.trans_le ?_) (by positivity))
  · simp only [d, w575353]; rfl
  · simp only [d, r1]; rfl
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
theorem det : w222084 := fun r m C w π Θ hC hw _ hΘ => by
  rcases r.eq_zero_or_pos with rfl | hr
  · refine (Finset.sum_eq_zero fun l _ => ?_).trans_le (by simp)
    rw [← w980487 (ι := Fin 2) 1]
    exact congrArg v818239 (_root_.funext fun h => by fin_cases h <;> simp)
  obtain ⟨K, C, w, rfl, rfl⟩ : ∃ (K : v896959) (C' : Matrix _ _ K.F) (w' : Fin m → Fin 2 × Fin r → Fin r → K.F),
      C = C'.map (algebraMap K.F w687479) ∧ w = fun l p i => algebraMap K.F w687479 (w' l p i) :=
    let x := Sum.elim (fun p : (Fin m → Fin r) × (Fin m → Fin r) => C p.1 p.2) fun p : Fin m × (Fin 2 × Fin r) × Fin r => w p.1 p.2.1 p.2.2
    ⟨.gen x, of fun I J => ⟨_, v896959.w551681 x (inl (I, J))⟩, fun l p i => ⟨_, v896959.w551681 x (inr (l, p, i))⟩, rfl, rfl⟩
  have e : ∀ {ι : Type} [Fintype ι] (x : ι → K.F) y, (∀ i, y i = algebraMap K.F w687479 (x i)) → v818239 y = w168457 x := fun x y h =>
    (congrArg v818239 (_root_.funext h)).trans (w466653 K x)
  have d : ∀ l (f : Fin r → Fin 2 × Fin r), (of fun i j => algebraMap K.F w687479 (w l (f i) j)).det =
      algebraMap K.F w687479 (of fun i => w l (f i)).det := fun l f => ((algebraMap K.F w687479).map_det (of fun i => w l (f i))).symm
  refine (Finset.sum_congr rfl fun l _ => e _ _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)).trans_le (w375192 hr C w π Θ
    (fun z => hC (((algebraMap K.F w687479).map_det C).symm.trans ((congrArg _ z).trans (map_zero _))))
    (fun l h z => (hw l h).1 ((d l _).trans ((congrArg _ z).trans (map_zero _)))) fun i => (e _ _ fun I => ?_).ge.trans (hΘ i))
  · exact (Finset.prod_congr rfl fun (h : Fin 2) _ => d l fun i => (h, i)).trans (map_prod _ _ .univ).symm
  · exact (Finset.prod_congr rfl fun (h : Fin 2) _ => d l fun i => π l (h, i)).trans (map_prod _ _ .univ).symm
  rw [RingHom.map_mulVec]
  exact congrArg (fun v => (_ *ᵥ v) I) (_root_.funext fun J => (map_prod _ _ _).symm)

section
variable {σ : Type} {g k : ℕ} {P Q : MvPolynomial σ ℤ}
theorem w221899 (h : v992012 g P) (l : g ≤ k) : v992012 k P := (w283160 σ σ g k P P).1 l h
theorem w932599 {m : ℤ} (h : m.natAbs ≤ 2 ^ g) : v992012 g (C m : MvPolynomial σ ℤ) := (w283160 σ σ g g 0 0).2.2.2.1 m h
theorem w279451 (h : v992012 g P) (h' : v992012 k Q) : v992012 (g + k) (P * Q) := (w283160 σ σ g k P Q).2.2.2.2.2.2.1 h h'
theorem v057790 (h : v992012 g P) : ∀ i, v992012 (g * i) (P ^ i)
  | 0 => (pow_zero P).symm ▸ w932599 (m := 1) le_rfl
  | i + 1 => (pow_succ P i).symm ▸ w279451 (v057790 h i) h
theorem v381367 {f : ℕ → MvPolynomial σ ℤ} : ∀ n, (∀ i < n, v992012 g (f i)) → v992012 (g + n) (∑ i ∈ .range n, f i)
  | 0, _ => (w283160 σ σ g 0 0 0).2.1
  | n + 1, h => (Finset.sum_range_succ f n).symm ▸ (w283160 σ σ (g + n) 0 _ _).2.2.2.2.2.1 (v381367 n fun i l => h i (by omega))
    (w221899 (h n (by omega)) (by omega))
theorem w925231 {p : Polynomial ℤ} {n : ℕ} (h : v992012 g P) (d : p.natDegree ≤ n) (c : ∀ i, (p.coeff i).natAbs ≤ 2 ^ k) :
    v992012 (k + g * n + (n + 1)) (Polynomial.aeval P p) := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le d)]
  exact v381367 _ fun i l => (smul_eq_C_mul (P ^ i) (p.coeff i)).symm ▸ w279451 (w932599 (c i)) (w221899 (v057790 h i) (Nat.mul_le_mul_left _ (by omega)))
end
theorem w779527 (g : ℕ) : ∃ E : ℕ → ℕ, E (T 4 g) ≤ T 18 g ∧ v819083.w842224 E := by
  refine ⟨_, ?_, v687809⟩
  refine w560616 14 4 ?_
  generalize T 4 g = R
  have a : Le 6 R (((R + 1) ^ 3 + 1) ^ 5) := ((((Le.v570375 (j := 0) le_rfl).add Le.v952775).pow Le.v952775).add Le.v952775).pow Le.v952775
  have b : Le 6 R (10 ^ 15) := Le.pow (j := 4) Le.v952775 Le.v952775
  have c := b.mul a
  generalize 10 ^ 15 * ((R + 1) ^ 3 + 1) ^ 5 = Z at c ⊢
  exact (Le.pow Le.v952775 (Le.pow Le.v952775 (Le.pow Le.v952775 c))).add Le.v952775
attribute [local irreducible] T in
theorem w565990 : w301542 := fun E Λ B _ _ _ _ n g mu y u H c ⟨d, dl, N, w314287, w380270, hm⟩ bu H0 hy ne v j w573381 hj α β => by
  classical
  have n0 : (N : E) ≠ 0 := Nat.cast_ne_zero.2 w314287.ne'
  have n1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 w314287
  have w753680 : ∀ p : InfinitePlace E, p N = N := fun p => by rw [← p.norm_embedding_eq]; simp
  have w951490 : ∀ l (p : InfinitePlace E), p (N * mu l) ≤ (N * N : ℕ) := fun l p => by
    rw [map_mul, w753680, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left ((hm l).2 p) N.cast_nonneg
  choose P p1 p2 w042049 w182631 using fun l => w181772 d (mul_pos w314287 w314287) (hm l).1 (w951490 l)
  obtain ⟨𝓔, hE, w814766⟩ := w779527 g
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim y mu := ⟨_, rfl⟩
  have G : ∀ {a} j, a ≤ g → Le j (T 0 g) a := fun _ h => .v570375 (w718892 0 h)
  obtain ⟨ρ, w575353, r1, t, r2, w080042⟩ : ∃ ρ : Λ → MvPolynomial (Fin n ⊕ Λ) ℤ, (∀ l, v992012 (T 4 g) (ρ l)) ∧ (∀ l, aeval x (ρ l) = 0) ∧
      ∃ t : Λ → E, (∀ l, t l ≠ 0) ∧ ∀ l o, aeval x (pderiv o (ρ l)) = if inr l = o then t l else 0 := by
    have q : ∀ l, aeval x (C (N : ℤ) * X (inr l) : MvPolynomial (Fin n ⊕ Λ) ℤ) = N * mu l := fun l => by simp [hx]
    refine ⟨fun l => Polynomial.aeval (C (N : ℤ) * X (inr l)) (P l), fun l => w221899 (w925231 (w279451 (w932599 (g := g) (w380270.trans Nat.lt_two_pow_self.le))
      ((w283160 _ Λ 0 0 0 0).2.2.1 _)) (p1 l) fun i => (p2 l i).trans (Nat.pow_le_pow_right two_pos (?_ : _ ≤ (N * N + 1) * g))) (le_trans ?_
        (w560616 4 0 ((((G 0 w380270).mul (G 0 w380270)).add ((G 0 le_rfl).add (.v952775 (a := 4)))).mul (.mono ((G 0 le_rfl).add (.v952775 (a := 1))))).mono)),
      fun l => (Polynomial.aeval_algHom_apply _ _ _).symm.trans ((q l).symm ▸ w042049 l), _, fun l => mul_ne_zero (w182631 l) n0, fun l o => ?_⟩
    · exact (add_one_mul _ _).ge
    · nlinarith [Nat.zero_le (N * N)]
    rw [w107538, q, pderiv_C_mul, pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  rw [← hx] at w573381 hj
  obtain rfl : (fun b => w015344 (fun k : B × Fin n => v k.1 k.2) (fun s k => aeval x (pderiv (inl s) (u k.1 k.2))) fun i => (b, i)) = j :=
    _root_.funext fun b => (hj b).2.symm
  have cs : card (Fin n ⊕ Λ) ≤ g := by rw [Fintype.card_sum, Fintype.card_fin]; omega
  refine ((w814766 (T 4 g) _ Λ (B × Fin n) ρ (fun k => u k.1 k.2) (fun _ => 1) (by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact w560616 2 0 ((G 1 cs).add ((G 0 (by omega)).mul (G 0 (by omega)))))
    (fun i => w221899 (w575353 i) (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
    (fun k => ⟨w221899 (bu _ _) (w433651 4 g), w932599 (m := 1) Nat.one_le_two_pow⟩) E x
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) 0) (fun k => v k.1 k.2) (fun s k => aeval x (pderiv (inl s) (u k.1 k.2))) ⟨r1, by
      rw [show (Matrix.of fun i j => aeval x (pderiv (inr j) (ρ i))) = .diagonal t from
        Matrix.ext fun i j => by simp [w080042, diagonal_apply], det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => r2 i, fun _ _ => rfl, fun s i => by simp [Fintype.sum_sum_type, w080042]⟩
    (fun k => by simp [w573381]) fun s k => by simp [Fintype.sum_sum_type]).resolve_left
      (fun ⟨Q, q0, w087246, w105579⟩ => ne ⟨Q, q0, w221899 w087246 (w161764 hE), by rwa [hx] at w105579⟩) (fun w i => (α w, i)) (fun w i => (β w, i))
      (fun _ => (hj _).1) fun _ => (hj _).1).trans ?_
  have d0 := v778051 E
  have h1 := Finset.sum_le_card_nsmul .univ (fun l => logHeight₁ (x l)) (finrank ℚ E * (H + (N * N : ℕ))) fun l _ => by
    rw [logHeight₁_eq_logHeight, logHeight_swap, hx]
    refine (div_le_iff₀' d0).1 ?_
    rcases l with i | l
    · exact (hy i).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have := v387518 (a := (N : E) • ![1, mu l]) (b := (1 : Unit → E)) (fun z => n0 ((mul_one _).symm.trans (congrFun z 0))) one_ne_zero
      (mul_pos w314287 w314287) (fun p => Fin.forall_fin_two.2 ⟨⟨(), by simp [w753680, w314287, n1]⟩, (), by simpa using w951490 l p⟩)
      fun p => Fin.forall_fin_two.2 ⟨⟨(), by simpa using w094009 p N⟩, (), by simpa using w265827 p (hm l).1⟩
    rw [w406690 _ n0, w168457.eq_1 1, logHeight_one, zero_div] at this
    exact this.trans (add_le_add H0 (w553964 (Nat.cast_pos.2 (mul_pos w314287 w314287))))
  have h2 : N * N + 𝓔 (T 4 g) * (𝓔 (T 4 g)).factorial * 3 * (g + g) ≤ T 30 g :=
    have a : ∀ {a} j, a ≤ g → Le j (T 18 g) a := fun _ h => .v570375 (w718892 18 h)
    w560616 6 18 (((a 4 w380270).mul (a 4 w380270)).add ((((Le.v570375 hE).mul (Le.v570375 hE).v576702).mul .v952775).mul ((a 3 le_rfl).add (a 3 le_rfl))))
  refine le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ((w456828.B.w474055.w668957 _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (Nat.cast_le.2 d) dl) (Nat.cast_nonneg _))) d0.le)) ((mul_add _ (H + (N * N : ℕ)) _).ge.trans
      (mul_le_mul_of_nonneg_left ((add_assoc _ _ _).trans_le (add_le_add le_rfl (by exact_mod_cast h2))) d0.le))
  rw [one_div_mul_eq_div, div_le_iff₀' (by positivity), ← Nat.cast_succ, ← nsmul_eq_mul]
  exact h1.trans (nsmul_le_nsmul_left (by positivity) ((w718892 4 cs).trans (Nat.le_succ _)))

end
end w858682.w114293

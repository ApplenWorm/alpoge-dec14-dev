module
public import P.M04883
public import P.M77159

@[expose] public section

noncomputable section

namespace w439130.w611278.w808686

open MvPolynomial w439130.V.w618655 w439130.w364882 w439130.v587466 w439130.w056416 w439130.w611278 Fintype Complex
open scoped Nat

variable {g M : ℕ}

private theorem w267993 {M : ℕ} (hM : 0 < M) : w794249 M ^ (8 * M) = exp (2 * Real.pi * I / M) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [w794249, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private theorem w316000 {M : ℕ} (hM : 0 < M) (n : ℕ) :
    exp (2 * Real.pi * I / M) ^ n = exp (2 * Real.pi * I / M) ^ (n % M) := by
  refine pow_eq_pow_mod n ?_
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [← Complex.exp_nat_mul, show (M : ℂ) * (2 * Real.pi * I / M) = 2 * Real.pi * I by field_simp]
  exact Complex.exp_two_pi_mul_I

private theorem w324625 (T : w651927 g M) :
    algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 T.root) =
      algebraMap ℂ (w660187 g) (w794249 M) := by
  rw [w651927.w968783, T.w898745,
    show algebraMap ℂ (w951984 g) (w794249 M) =
      algebraMap (w034115 g) (w951984 g) (algebraMap ℂ (w034115 g) (w794249 M)) from rfl,
    w894224, AlgHom.commutes]

theorem w651927.w458744 (T : w651927 g M) (hM : 0 < M) (n : ℕ) :
    algebraMap ℂ (w660187 g) (exp (2 * Real.pi * I / M) ^ n) =
      algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.root ^ (8 * M * (n % M)))) := by
  rw [w316000 hM, ← w267993 hM, ← pow_mul]
  simp only [map_pow, w324625]

theorem w651927.w163639 (T : w651927 g M) (E : Fin g → w935068 g M) :
    algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.D E)) = T.c * w837711 g (w829896 M E) := by
  rw [w651927.w968783, T.w091052, w436613]

theorem w532219 (T : w651927 g M) {N : ℕ} {k : Fin T.r}
    (P : w126505 (T.w613535 N k) (w935068 g M) g (w907575 (g := g) M))
    (hPc : P.w526046 = w024281 M) (w403388 : P.volume = w375369 g T.c) (E : Fin g → w935068 g M)
    (j : Fin g) (e : w935068 g M) :
    ∑ l, P.w810337 E j l * w024281 M e l =
      algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.D (Function.update E j e))) := by
  have h := P.w982166 E j e
  rw [hPc] at h
  rw [h, P.w171474, w403388, hPc, w261789, w651927.w163639]

theorem w333079 (T : w651927 g M) {N : ℕ} {k : Fin T.r}
    (P : w126505 (T.w613535 N k) (w935068 g M) g (w907575 (g := g) M))
    (w513159 : ∀ j f, P.deriv j f = w895158 j f) (E : Fin g → w935068 g M) (j : Fin g)
    (a b : w935068 g M) :
    w907575 M b * P.field E j (w907575 M a) - w907575 M a * P.field E j (w907575 M b) =
      ∑ l, P.w810337 E j l * (w907575 M b * w895158 l (w907575 M a) -
        w907575 M a * w895158 l (w907575 M b)) := by
  simp [w126505.field, Finset.mul_sum, ← Finset.sum_sub_distrib, w513159]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem w822546 (T : w651927 g M) (hM : 0 < M) (h2 : 2 ∣ M) {N : ℕ} {k : Fin T.r}
    (P : w126505 (T.w613535 N k) (w935068 g M) g (w907575 (g := g) M))
    (w513159 : ∀ j f, P.deriv j f = w895158 j f) (hPc : P.w526046 = w024281 M)
    (w403388 : P.volume = w375369 g T.c) (E : Fin g → w935068 g M) (j : Fin g) {a b c d : w935068 g M}
    (h : w974279 a b c d) :
    ∃ (q : w249640 g → w653895 g M) (n : w249640 g → ℕ),
      (2 : w660187 g) ^ g * w837711 g (w252331 M c) * w837711 g (w252331 M d) *
          (w907575 M b * P.field E j (w907575 M a) -
            w907575 M a * P.field E j (w907575 M b)) =
        ∑ p, algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.root ^ (8 * M * (n p % M)) *
          X (Sum.inl (T.w693887.symm (q p).2.2.1)) * T.D (Function.update E j (q p).2.2.2))) *
            w907575 M (q p).1 * w907575 M (q p).2.1 := by
  obtain ⟨q, n, hw⟩ := w222175 hM h2 h
  refine ⟨q, n, ?_⟩
  rw [w333079 T P w513159, Finset.mul_sum]
  simp_rw [show ∀ l, (2 : w660187 g) ^ g * w837711 g (w252331 M c) * w837711 g (w252331 M d) *
      (P.w810337 E j l * (w907575 M b * w895158 l (w907575 M a) -
        w907575 M a * w895158 l (w907575 M b))) =
      P.w810337 E j l * ((2 : w660187 g) ^ g * w837711 g (w252331 M c) * w837711 g (w252331 M d) *
        (w907575 M b * w895158 l (w907575 M a) -
          w907575 M a * w895158 l (w907575 M b))) from fun l => by ring, hw,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs := w532219 T P hPc w403388 E j (q p).2.2.2
  simp only [map_mul, w651927.w297230, ← w651927.w458744 T hM, ← hs,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

section Bounds

variable {σ : Type}

private theorem w175792 {a b : ℕ} {P : MvPolynomial σ ℤ} (hab : a ≤ b) (h : v992012 a P) : v992012 b P :=
  (w951798 σ σ a b P P).1 hab h

private theorem w558296 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 a P) (hQ : v992012 b Q) :
    v992012 (a + b) (P * Q) :=
  (w951798 σ σ a b P Q).2.2.2.2.2.2.1 hP hQ

private theorem w018077 {a : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 a P) (e : ℕ) : v992012 (e * a) (P ^ e) :=
  (w951798 σ σ a a P P).2.2.2.2.2.2.2.1 hP e

private theorem w713215 (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  (w951798 σ σ 1 1 (X i) (X i)).2.2.1 i

private theorem w977962 (m : ℕ) : v992012 m (C (m : ℤ) : MvPolynomial σ ℤ) :=
  (w951798 σ σ m m 0 0).2.2.2.1 m (by simpa using (Nat.lt_two_pow_self).le)

private theorem w883984 {ι : Type} [Fintype ι] {a : ℕ} (f : ι → MvPolynomial σ ℤ) (h : ∀ i, v992012 a (f i)) :
    v992012 (a + Fintype.card ι) (∑ i, f i) :=
  ((w951798 σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ f fun i _ => h i).1

private theorem w124040 {a : ℕ} (p : Prop) [Decidable p] {P : MvPolynomial σ ℤ} (h : v992012 a P) :
    v992012 a (if p then P else 0) := by
  split_ifs
  · exact h
  · exact (w951798 σ σ a a P P).2.1

end Bounds

theorem w284411.w665733 {T : w651927 g M} {s : ℕ} (hs : w284411 T s) :
    card (w935068 g M) ≤ s := by
  obtain ⟨τ, _, y, hy, w887369⟩ := hs.sized
  have h := w887369.2.1
  have hc : card (w935068 g M) = card T.cone.θ := (Fintype.card_congr T.w693887).symm
  simp only [Fintype.card_sum] at h
  omega

private theorem w051708 {X L A B R : Type} [Fintype X] [Fintype L] [DecidableEq L] [CommRing A]
    [CommRing B] [CommRing R] (w793167 : A →+* B) (w868515 : B →+* R) (c : X → Prop) [DecidablePred c] (pr : X → L)
    (f : X → A) (w : L → R) :
    ∑ p, w868515 (w793167 (∑ x, if c x ∧ pr x = p then f x else 0)) * w p =
      ∑ x, if c x then w868515 (w793167 (f x)) * w (pr x) else 0 := by
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hc : c x
  · simp only [hc, true_and, apply_ite w793167, apply_ite w868515, map_zero, ite_mul, zero_mul, ↓reduceIte]
    rw [Finset.sum_ite_eq]
    simp
  · simp [hc]

open scoped Classical in
theorem w776790 {G : ℕ → ℕ} (hG : w767388 G) (hA : w247482 G) {s : ℕ} {T : w651927 g M}
    (hL : w131898 g M) (hs : w284411 T s) {N : ℕ} (k : Fin T.r)
    (P : w126505 (T.w613535 N k) (w935068 g M) g (w907575 (g := g) M))
    (w513159 : ∀ j f, P.deriv j f = w895158 j f) (hPc : P.w526046 = w024281 M)
    (w403388 : P.volume = w375369 g T.c) (E : Fin g → w935068 g M) (j : Fin g) (a b : w935068 g M) :
    ∃ Q : w935068 g M × w935068 g M → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ,
      (∀ p, v992012 (G^[7] s) (Q p)) ∧
      ((2 ^ g * ((G^[2] s)!) ^ 2 : ℕ) : w660187 g) *
          algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.ch k)) ^ 2 *
          (w907575 M b * P.field E j (w907575 M a) -
            w907575 M a * P.field E j (w907575 M b)) =
        ∑ p, algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (Q p)) * w907575 M p.1 *
          w907575 M p.2 := by
  classical
  have hM : 0 < M := hL.2.1
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hL.2.2.1
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  obtain ⟨r₂, hr₂⟩ : ∃ r : w935068 g M, ∀ i, (r.1 i : ℕ) = ((a.1 i : ℕ) + b.1 i + a.1 i) % 2 ∧
      (r.2 i : ℕ) = ((a.2 i : ℕ) + b.2 i + a.2 i) % 2 :=
    ⟨(fun i => ⟨_, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) hM2⟩,
      fun i => ⟨_, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) hM2⟩), fun i => ⟨rfl, rfl⟩⟩
  have hEven : ∀ c d, w319653 c a → w319653 d r₂ → w974279 a b c d := by
    intro c d hc hd i
    obtain ⟨h1, w860464⟩ := hc i
    obtain ⟨h3, w977972⟩ := hd i
    obtain ⟨h4, w110434⟩ := hr₂ i
    constructor <;> rw [Nat.even_iff] <;> omega
  have w036682 : ∀ c d, ∃ (q : w249640 g → w653895 g M) (n : w249640 g → ℕ),
      w319653 c a → w319653 d r₂ →
      (2 : w660187 g) ^ g * w837711 g (w252331 M c) * w837711 g (w252331 M d) *
          (w907575 M b * P.field E j (w907575 M a) -
            w907575 M a * P.field E j (w907575 M b)) =
        ∑ p, algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.root ^ (8 * M * (n p % M)) *
          X (Sum.inl (T.w693887.symm (q p).2.2.1)) * T.D (Function.update E j (q p).2.2.2))) *
            w907575 M (q p).1 * w907575 M (q p).2.1 := by
    intro c d
    by_cases hcd : w319653 c a ∧ w319653 d r₂
    · obtain ⟨q, n, h⟩ := w822546 T hM h2 P w513159 hPc w403388 E j (hEven c d hcd.1 hcd.2)
      exact ⟨q, n, fun _ _ => h⟩
    · exact ⟨fun _ => (a, a, a, a), fun _ => 0, fun h1 h3 => absurd ⟨h1, h3⟩ hcd⟩
  choose q n hq using w036682
  obtain ⟨N₁, U₁, hN₁, w412312, hU₁, hch₁⟩ := w981642 hG hA hs k a
  obtain ⟨N₂, U₂, hN₂, w982266, hU₂, hch₂⟩ := w981642 hG hA hs k r₂
  obtain ⟨K₁, hK₁⟩ : N₁ ∣ (G^[2] s)! := Nat.dvd_factorial hN₁ w412312
  obtain ⟨K₂, hK₂⟩ : N₂ ∣ (G^[2] s)! := Nat.dvd_factorial hN₂ w982266
  set term : w935068 g M × w935068 g M × w249640 g → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ :=
    fun x => C ((K₁ * K₂ : ℕ) : ℤ) * U₁ x.1 * U₂ x.2.1 * (T.root ^ (8 * M * (n x.1 x.2.1 x.2.2 % M)) *
      X (Sum.inl (T.w693887.symm (q x.1 x.2.1 x.2.2).2.2.1)) * T.D (Function.update E j (q x.1 x.2.1 x.2.2).2.2.2))
    with w220495
  refine ⟨fun p => ∑ x, if (w319653 x.1 a ∧ w319653 x.2.1 r₂) ∧
    ((q x.1 x.2.1 x.2.2).1, (q x.1 x.2.1 x.2.2).2.1) = p then term x else 0, fun p => ?_, ?_⟩
  · have hMs : M ≤ s := by have := hs.level; omega
    have hgs : g ≤ s := by have := hs.level; omega
    have hcc := hs.w665733
    have h5 : ∀ i, i ≤ 5 → G^[i] s ≤ G^[5] s := fun i hi => w767388.w324033 hG hi le_rfl
    have w850987 : 1000 ≤ G^[2] s := w767388.w397981 hG s
    have w896231 : (G^[2] s)! ≤ G^[3] s := w767388.v435866 hG le_rfl
    have hK : K₁ * K₂ ≤ G^[5] s := by
      have w578897 : K₁ ≤ (G^[2] s)! := hK₁ ▸ Nat.le_mul_of_pos_left K₁ hN₁
      have w053627 : K₂ ≤ (G^[2] s)! := hK₂ ▸ Nat.le_mul_of_pos_left K₂ hN₂
      exact (Nat.mul_le_mul w578897 w053627).trans ((w767388.v904578 hG w896231 w896231).trans (h5 4 (by norm_num)))
    have w376869 : 8 * s * s * s ≤ G^[5] s := by
      have a1 : 8 * s ≤ G^[3] s := w767388.v904578 hG (by omega) (w767388.w016201 hG 2 s)
      have a2 : 8 * s * s ≤ G^[4] s := w767388.v904578 hG a1 (w767388.w016201 hG 3 s)
      exact w767388.v904578 hG a2 (w767388.w016201 hG 4 s)
    have w696009 : s ≤ G^[5] s := w767388.w016201 hG 5 s
    have hV : 6 * G^[5] s ≤ G^[6] s := by
      have w911673 : 6 ≤ G^[5] s := by have := h5 2 (by norm_num); omega
      exact (Nat.mul_le_mul_right _ w911673).trans (w767388.v904578 hG le_rfl le_rfl)
    have w593761 : ∀ x, v992012 (G^[6] s) (term x) := by
      intro x
      have he : 8 * M * (n x.1 x.2.1 x.2.2 % M) * s ≤ G^[5] s := by
        have w715728 : n x.1 x.2.1 x.2.2 % M ≤ s := (Nat.mod_lt _ hM).le.trans hMs
        refine le_trans ?_ w376869
        gcongr
      have hb := w558296 (w558296 (w558296 (w977962 (σ := T.cone.θ ⊕ T.cone.η) (K₁ * K₂))
        (hU₁ x.1)) (hU₂ x.2.1)) (w558296 (w558296 (w018077 hs.w382262.2.2.2
          (8 * M * (n x.1 x.2.1 x.2.2 % M))) (w713215 (Sum.inl (T.w693887.symm (q x.1 x.2.1 x.2.2).2.2.1))))
          (hs.w382262.2.1 (Function.update E j (q x.1 x.2.1 x.2.2).2.2.2)))
      refine w175792 ?_ hb
      have := h5 2 (by norm_num)
      omega
    have hcard : Fintype.card (w935068 g M × w935068 g M × w249640 g) ≤ G^[6] s := by
      have w351557 : card (w249640 g) = 2 * (2 ^ g * 2 ^ g) := by simp [w249640]
      rw [Fintype.card_prod (w935068 g M), Fintype.card_prod (w935068 g M) (w249640 g), w351557]
      have w747348 : 2 ^ g ≤ G^[1] s := (pow_le_pow_right₀ (by norm_num) hgs).trans (w767388.w089393 hG le_rfl)
      have w583709 : 2 ^ g * 2 ^ g ≤ G^[2] s := w767388.v904578 hG w747348 w747348
      have w462446 : 2 * (2 ^ g * 2 ^ g) ≤ G^[3] s := w767388.v904578 hG (by omega) w583709
      have w810668 : card (w935068 g M) * (2 * (2 ^ g * 2 ^ g)) ≤ G^[4] s :=
        w767388.v904578 hG (hcc.trans (w767388.w016201 hG 3 s)) w462446
      have w623347 : card (w935068 g M) * (card (w935068 g M) * (2 * (2 ^ g * 2 ^ g))) ≤ G^[5] s :=
        w767388.v904578 hG (hcc.trans (w767388.w016201 hG 4 s)) w810668
      exact w623347.trans (w767388.w324033 hG (show 5 ≤ 6 by norm_num) le_rfl)
    exact w175792 (w767388.v707039 hG le_rfl hcard) (w883984 _ fun x => w124040 _ (w593761 x))
  · have hF : ((2 ^ g * ((G^[2] s)!) ^ 2 : ℕ) : w660187 g) = ((K₁ * K₂ : ℕ) : w660187 g) * N₁ * N₂ * 2 ^ g := by
      have h : ((G^[2] s)!) ^ 2 = N₁ * K₁ * (N₂ * K₂) := by rw [sq, ← hK₁, ← hK₂]
      rw [h]
      push_cast
      ring
    have hcd : ∀ c d, ((K₁ * K₂ : ℕ) : w660187 g) *
        (algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (U₁ c)) *
          (if w319653 c a then w837711 g (w252331 M c) else 0)) *
        (algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (U₂ d)) *
          (if w319653 d r₂ then w837711 g (w252331 M d) else 0)) *
        ((2 : w660187 g) ^ g * (w907575 M b * P.field E j (w907575 M a) -
            w907575 M a * P.field E j (w907575 M b))) =
        ∑ i, if w319653 c a ∧ w319653 d r₂ then
          algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (term (c, d, i))) *
            w907575 M (q c d i).1 * w907575 M (q c d i).2.1 else 0 := by
      intro c d
      by_cases hc : w319653 c a
      · by_cases hd : w319653 d r₂
        · simp only [hc, hd, and_self, ↓reduceIte]
          have h := hq c d hc hd
          calc _ = ((K₁ * K₂ : ℕ) : w660187 g) *
                algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (U₁ c)) *
                algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (U₂ d)) *
                ((2 : w660187 g) ^ g * w837711 g (w252331 M c) * w837711 g (w252331 M d) *
                  (w907575 M b * P.field E j (w907575 M a) -
                    w907575 M a * P.field E j (w907575 M b))) := by ring
            _ = _ := by
              rw [h, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [w220495, map_mul, map_natCast]
              ring
        · simp [hd]
      · simp [hc]
    calc _ = ((K₁ * K₂ : ℕ) : w660187 g) *
          ((N₁ : w660187 g) * algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.ch k))) *
          ((N₂ : w660187 g) * algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.ch k))) *
          ((2 : w660187 g) ^ g * (w907575 M b * P.field E j (w907575 M a) -
            w907575 M a * P.field E j (w907575 M b))) := by
          rw [hF]
          ring
      _ = ∑ c, ∑ d, ∑ i, if w319653 c a ∧ w319653 d r₂ then
          algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (term (c, d, i))) *
            w907575 M (q c d i).1 * w907575 M (q c d i).2.1 else 0 := by
          rw [hch₁, hch₂, mul_assoc ((K₁ * K₂ : ℕ) : w660187 g), Finset.sum_mul_sum, Finset.mul_sum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← hcd c d]
          ring
      _ = _ := by
          have hl := w051708 (Ideal.Quotient.mk T.cone.I) (algebraMap T.cone.w708171 (w660187 g))
            (fun x : w935068 g M × w935068 g M × w249640 g =>
              w319653 x.1 a ∧ w319653 x.2.1 r₂)
            (fun x => ((q x.1 x.2.1 x.2.2).1, (q x.1 x.2.1 x.2.2).2.1)) term
            (fun p => w907575 M p.1 * w907575 M p.2)
          beta_reduce at hl
          simp only [mul_assoc] at hl ⊢
          rw [hl, Fintype.sum_prod_type]
          simp only [Fintype.sum_prod_type]

end w439130.w611278.w808686

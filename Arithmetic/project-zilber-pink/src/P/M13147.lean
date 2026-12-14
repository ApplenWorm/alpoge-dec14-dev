module
public import P.M28860
public import P.M03396
public import P.M81379

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open w351061 NumberField MvPolynomial w439130.V.w874488 w439130.V.w874488.v798222 w439130.V.w618655
  w439130.V.w618655.w798481
open w439130.w966260.w930355 (w526300 w187810 w423254 w289370 w856059 w192587
  w748342 w473754 w775602 w673611)

section w991617

private theorem w586498 {σ : Type} {g h : ℕ} {p : MvPolynomial σ ℤ} (hp : v992012 g p)
    (hgh : g ≤ h) : v992012 h p :=
  ⟨hp.1.trans hgh, hp.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem w231464 {σ : Type} (h : ℕ) : v992012 h (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem w002415 {σ : Type} (h : ℕ) : v992012 h (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change w526300 (1 : MvPolynomial σ ℤ) ≤ 2 ^ h
  rw [w775602]
  exact Nat.one_le_two_pow

private theorem w721313 {σ : Type} (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X _).le, ?_⟩
  change w526300 (X i : MvPolynomial σ ℤ) ≤ 2 ^ 1
  rw [X, w289370, Int.natAbs_one]
  norm_num

private theorem w097468 {σ τ : Type} (e : σ → τ) (p : MvPolynomial σ ℤ) :
    w526300 (rename e p) ≤ w526300 p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (w856059 _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rename_monomial, w289370]

private theorem w903527 {σ τ : Type} (e : σ → τ) {g : ℕ} {p : MvPolynomial σ ℤ}
    (hp : v992012 g p) : v992012 g (rename e p) :=
  ⟨(totalDegree_rename_le e p).trans hp.1, (w097468 e p).trans hp.2⟩

private theorem w371948 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    {σ : Type} (ξ : σ → F) (hξ : ∀ i, w (ξ i) ≤ 1) (p : MvPolynomial σ ℤ) :
    w (aeval ξ p) ≤ w526300 p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (w.1.sum_le _ _).trans ?_
  rw [w526300, Nat.cast_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  change w (aeval ξ (monomial s (p.coeff s))) ≤ _
  rw [aeval_monomial, map_mul, algebraMap_int_eq, eq_intCast, w823990,
    Nat.cast_natAbs, Int.cast_abs]
  have w728137 : w (s.prod fun i k => ξ i ^ k) ≤ 1 := by
    rw [Finsupp.prod, map_prod]
    exact Finset.prod_le_one₀ (fun i _ => apply_nonneg _ _) fun i _ => by
      rw [map_pow]; exact pow_le_one₀ (apply_nonneg _ _) (hξ i)
  exact (mul_le_mul_of_nonneg_left w728137 (abs_nonneg _)).trans (mul_one _).le

end w991617

section Quotients
variable {K τ : Type} [Field K] {y : τ → K}

private theorem w326829 {x : K} {g h : ℕ} (hx : w913216 g y x) (hgh : g ≤ h) :
    w913216 h y x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, w586498 ha hgh, w586498 hb hgh, h0, he⟩

private theorem w968304 {h : ℕ} {p : MvPolynomial τ ℤ} (hp : v992012 h p) :
    w913216 h y (aeval y p) :=
  ⟨p, 1, hp, w002415 h, by simp, by simp⟩

private theorem w462380 {h : ℕ} {x : K} (hx : w913216 h y x) : w913216 h y x⁻¹ := by
  obtain ⟨a, b, ha, hb, w055743, hab⟩ := hx
  by_cases h0 : x = 0
  · exact ⟨0, 1, w231464 h, w002415 h, by simp, by simp [h0]⟩
  · refine ⟨b, a, hb, ha, ?_, ?_⟩
    · rw [← hab]; exact mul_ne_zero w055743 h0
    · rw [← hab, mul_assoc, mul_inv_cancel₀ h0, mul_one]

private theorem w374898 {ι : Type} [Fintype ι] {h' : ℕ} (a b : ι → MvPolynomial τ ℤ)
    (ha : ∀ l, v992012 h' (a l)) (hb : ∀ l, v992012 h' (b l)) {w : ι → K}
    (hw : ∀ l, aeval y (b l) * w l = aeval y (a l)) {h : ℕ} (p : MvPolynomial ι ℤ)
    (hp : v992012 h p) : ∃ q : MvPolynomial τ ℤ, v992012 (h + Fintype.card ι * h * h') q ∧
      aeval y q = aeval w p * aeval y (∏ l, b l ^ h) := by
  classical
  have hs : ∀ s ∈ p.support, ∀ l, s l ≤ h := fun s hs l =>
    (w673611 s l).trans ((le_totalDegree hs).trans hp.1)
  have hfac : ∀ s ∈ p.support, ∀ l, v992012 (h * h') (a l ^ s l * b l ^ (h - s l)) := by
    intro s w217862 l
    have w721173 : s l + (h - s l) = h := by have := hs s w217862 l; omega
    refine ⟨(totalDegree_mul _ _).trans ?_, ?_⟩
    · calc (a l ^ s l).totalDegree + (b l ^ (h - s l)).totalDegree
          ≤ s l * h' + (h - s l) * h' :=
            add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (ha l).1))
              ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hb l).1))
        _ = h * h' := by rw [← add_mul, w721173]
    · change w526300 _ ≤ _
      refine (w748342 _ _).trans ?_
      calc w526300 (a l ^ s l) * w526300 (b l ^ (h - s l))
          ≤ (2 ^ h') ^ s l * (2 ^ h') ^ (h - s l) :=
            Nat.mul_le_mul ((w473754 _ _).trans (Nat.pow_le_pow_left (ha l).2 _))
              ((w473754 _ _).trans (Nat.pow_le_pow_left (hb l).2 _))
        _ = 2 ^ (h * h') := by rw [← pow_add, ← pow_mul, w721173, mul_comm]
  have w728137 : ∀ s ∈ p.support,
      v992012 (Fintype.card ι * (h * h')) (∏ l, (a l ^ s l * b l ^ (h - s l))) := by
    intro s w217862
    refine ⟨(totalDegree_finsetProd _ _).trans ?_, ?_⟩
    · refine (Finset.sum_le_sum fun l _ => (hfac s w217862 l).1).trans ?_
      simp
    · change w526300 _ ≤ _
      refine (w192587 _ _).trans ?_
      refine (Finset.prod_le_prod fun l _ => (hfac s w217862 l).2).trans ?_
      rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
  refine ⟨∑ s ∈ p.support, C (p.coeff s) * ∏ l, (a l ^ s l * b l ^ (h - s l)), ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s w217862 => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (w728137 s w217862).1.trans (by rw [mul_assoc]; omega)
  · change w526300 _ ≤ _
    refine (w856059 _ _).trans ?_
    calc ∑ s ∈ p.support, w526300 (C (p.coeff s) * ∏ l, (a l ^ s l * b l ^ (h - s l)))
        ≤ ∑ s ∈ p.support, (p.coeff s).natAbs * 2 ^ (Fintype.card ι * (h * h')) := by
          refine Finset.sum_le_sum fun s w217862 => (w748342 _ _).trans ?_
          rw [C_apply, w289370]
          exact Nat.mul_le_mul_left _ (w728137 s w217862).2
      _ = (∑ s ∈ p.support, (p.coeff s).natAbs) * 2 ^ (Fintype.card ι * (h * h')) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ h * 2 ^ (Fintype.card ι * (h * h')) := Nat.mul_le_mul_right _ hp.2
      _ = 2 ^ (h + Fintype.card ι * h * h') := by rw [← pow_add, mul_assoc]
  · have w000881 : aeval w p = ∑ s ∈ p.support, algebraMap ℤ K (p.coeff s) * ∏ l, w l ^ s l := by
      rw [aeval_def]
      exact eval₂_eq' _ _ _
    rw [w000881, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun s w217862 => ?_
    simp only [map_mul, aeval_C, map_prod, map_pow]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    have w721173 : s l + (h - s l) = h := by have := hs s w217862 l; omega
    rw [← hw l, show aeval y (b l) ^ h = aeval y (b l) ^ s l * aeval y (b l) ^ (h - s l) by
      rw [← pow_add, w721173]]
    ring

private theorem w926688 {ι : Type} [Fintype ι] {w : ι → K} {h h' : ℕ}
    (hw : ∀ l, w913216 h' y (w l)) {x : K} (hx : w913216 h w x) :
    w913216 (h + Fintype.card ι * h * h') y x := by
  choose a b ha hb w055743 hab using hw
  obtain ⟨p, q, hp, hq, w190203, hpq⟩ := hx
  obtain ⟨p', hp', hpe⟩ := w374898 a b ha hb hab p hp
  obtain ⟨q', hq', w221290⟩ := w374898 a b ha hb hab q hq
  have hB : aeval y (∏ l, b l ^ h) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => by rw [map_pow]; exact pow_ne_zero _ (w055743 l)
  refine ⟨p', q', hp', hq', by rw [w221290]; exact mul_ne_zero w190203 hB, ?_⟩
  rw [w221290, hpe, ← hpq]
  ring

end Quotients

section Pair
variable (P : Pair)

private theorem w523247 (b : Fin (P.M + 1)) : w913216 1 P.x (P.x b) :=
  ⟨X b, 1, w721313 b, w002415 1, by simp, by simp⟩

private theorem w506510 (j b : Fin (P.M + 1)) :
    w913216 1 P.x (P.x j / P.x b) := by
  refine ⟨X j, X b, w721313 j, w721313 b, by simpa using P.x_ne b, ?_⟩
  have := P.x_ne b
  rw [aeval_X, aeval_X]
  field_simp

end Pair

section w057328
variable {G : ℕ → ℕ}

private theorem w801337 (a b : ℕ) : (b + 2) ^ 100 ≤ w522146 a b := by
  unfold w522146
  have h : 100 ≤ (a + 10) ^ 2 :=
    calc 100 = 10 ^ 2 := by norm_num
      _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact (Nat.pow_le_pow_left (by omega) 100).trans (Nat.pow_le_pow_right (by omega) h)

private theorem w100020 (w619423 : ∀ b, (b + 2) ^ 100 ≤ G b) (b : ℕ) :
    b * b + 4 * b + 4 ≤ G b := by
  have h := (Nat.pow_le_pow_right (show 0 < b + 2 by omega) (show 2 ≤ 100 by norm_num)).trans
    (w619423 b)
  have : (b + 2) ^ 2 = b * b + 4 * b + 4 := by ring
  omega

end w057328

section Sections
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem w388521 (w619423 : ∀ b, (b + 2) ^ 100 ≤ G b) {g : ℕ}
    (hP : w260337 g P T) {m k N : ℕ} {f : Fin N → P.K} (C : w874488.v748001 P m k f)
    (hC : w855163 g C) (w513829 : ∀ t a l, w913216 (G g) P.x (P.w965591 (C.u t a l)))
    (i : Fin N) : w913216 (G (G g)) P.x (f i) := by
  classical
  obtain ⟨t, ht, hst⟩ : ∃ t ∈ Finset.univ.filter (fun t => C.w667821 t = 0),
      w806722 P 0 (C.r t * C.s t) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [C.partition 0]; exact Nat.cast_ne_zero.2 C.den_pos.ne')
  have hs : w806722 P (C.w667821 t) (C.s t) ≠ 0 := by
    rw [(Finset.mem_filter.1 ht).2]
    unfold w806722 at hst ⊢
    rw [map_mul] at hst
    exact right_ne_zero_of_mul hst
  have hsq := w100020 w619423 g
  have hgg := Nat.zero_le (g * g)
  have h1 : 1 ≤ G g := by linarith
  have w202164 : 4 * g ≤ G g := by linarith
  let W : Option (Fin (P.M + 1)) ⊕ (Fin C.w982453 × Fin m) → P.K :=
    Sum.elim (fun o => o.elim (P.x (C.w667821 t)) fun j => P.x j / P.x (C.w667821 t))
      fun q => P.w965591 (C.u t q.1 q.2)
  have hW : ∀ l, w913216 (G g) P.x (W l) := by
    rintro ((_ | j) | ⟨a, l⟩)
    · exact w326829 (w523247 P (C.w667821 t)) h1
    · change w913216 _ _ (P.x j / P.x (C.w667821 t))
      exact w326829 (w506510 P j (C.w667821 t)) h1
    · exact w513829 t a l
  have hX : ∀ q,
      w526300 (X q : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.w982453 × Fin m)) ℤ) = 1 :=
    fun q => by rw [X, w289370, Int.natAbs_one]
  have w795580 : (X (Sum.inl none) ^ k * ∑ a, rename (Sum.inl ∘ some) (C.c t i a) *
      ∏ l, (X (Sum.inr (a, l)) : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.w982453 × Fin m)) ℤ)
        ).totalDegree ≤ k + (g + m) := by
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
    · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
      refine (totalDegree_mul _ _).trans (add_le_add
        ((totalDegree_rename_le _ _).trans (hC.2.2.1 t i a).1) ?_)
      refine (totalDegree_finsetProd _ _).trans ?_
      simp [totalDegree_X]
  have w239942 : w526300 (X (Sum.inl none) ^ k * ∑ a, rename (Sum.inl ∘ some) (C.c t i a) *
      ∏ l, (X (Sum.inr (a, l)) : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.w982453 × Fin m)) ℤ))
        ≤ C.w982453 * 2 ^ g := by
    refine (w748342 _ _).trans ?_
    refine (Nat.mul_le_mul ((w473754 _ _).trans (by rw [hX, one_pow]))
      ((w856059 _ _).trans (Finset.sum_le_sum (g := fun _ => 2 ^ g) fun a _ => ?_))).trans
      (by simp)
    refine (w748342 _ _).trans ?_
    refine (Nat.mul_le_mul ((w097468 _ _).trans (hC.2.2.1 t i a).2)
      ((w192587 _ _).trans (Finset.prod_le_one fun l _ => (hX _).le))).trans (mul_one _).le
  have w144707 : C.w982453 ≤ 2 ^ g :=
    (show C.w982453 ≤ g by have := hC.1; omega).trans Nat.lt_two_pow_self.le
  have hquot : w913216 (G g) W (f i) := by
    refine ⟨_, _,
      w586498 (⟨w795580.trans (by have := hC.1; omega), w239942.trans ?_⟩ : v992012 (4 * g) _) w202164,
      w586498 (w903527 (Sum.inl ∘ some) (hC.2.1 t).1) (by linarith), ?_, ?_⟩
    · calc C.w982453 * 2 ^ g ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ w144707
        _ = 2 ^ (2 * g) := by ring
        _ ≤ 2 ^ (4 * g) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · rwa [aeval_rename]
    · have he := C.expand t i
      unfold w806722 at he
      simp only [map_mul, map_pow, map_sum, map_prod, aeval_X, aeval_rename]
      change aeval (fun j => P.x j / P.x (C.w667821 t)) (C.s t) * f i =
        P.x (C.w667821 t) ^ k * ∑ a, aeval (fun j => P.x j / P.x (C.w667821 t)) (C.c t i a) *
          ∏ l, P.w965591 (C.u t a l)
      rw [← he]
      have := pow_ne_zero k (P.x_ne (C.w667821 t))
      field_simp
  have hcard : Fintype.card (Option (Fin (P.M + 1)) ⊕ (Fin C.w982453 × Fin m)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have hM := hP.1
    have hc := hC.1
    have htm : C.w982453 * m ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    linarith
  refine w326829 (w926688 hW hquot) ?_
  have hh := w619423 (G g)
  calc G g + Fintype.card (Option (Fin (P.M + 1)) ⊕ (Fin C.w982453 × Fin m)) * G g * G g
      ≤ G g + G g * G g * G g := by gcongr
    _ ≤ (G g + 2) ^ 3 := by nlinarith
    _ ≤ (G g + 2) ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ G (G g) := hh

end Sections

theorem w443566 : w932927 := by
  classical
  intro a₀ G G' w878374 w170365 g P T m k N f C hf hP hD hC
  obtain ⟨⟨-, w350180⟩, hG'⟩ := w878374
  have w619423 : ∀ b, (b + 2) ^ 100 ≤ G b := fun b => (w801337 a₀ b).trans (w350180 b)
  have w759487 : id ≤ G := fun b => by
    have := w100020 w619423 b
    have := Nat.zero_le (b * b)
    simp only [id]
    linarith
  have w378092 : ∀ {i : ℕ}, i ≤ 9 → G^[i] g ≤ G' g := fun hi =>
    (Function.monotone_iterate_of_id_le w759487 hi g).trans (hG' g)
  have hsq := w100020 w619423 g
  have hgg := Nat.le_mul_self g
  have w633919 : G (G g) ≤ G' g := w378092 (i := 2) (by norm_num)
  have w417284 : G g ≤ G' g := w378092 (i := 1) (by norm_num)
  have w839725 : g ≤ G' g := le_trans (by linarith) w417284
  have w313712 : 1 ≤ G' g := le_trans (by linarith) w417284
  have w513829 : ∀ t a l, w913216 (G g) P.x (P.w965591 (C.u t a l)) :=
    fun t a l => ((w170365 g P T hP).2 hD).2 _ fun i => hC.2.2.2 t a l i
  have w114966 : ∀ i, w913216 (G (G g)) P.x (f i) := w388521 w619423 hP C hC w513829
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by simpa using Function.ne_iff.1 hf
  obtain ⟨j₀, w095346⟩ := P.proper
  have hcb := hC.1
  let e := (Fintype.equivFin
    {q : Fin C.w497879 × Fin C.w982453 × Fin m // P.w965591 (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  refine ⟨_, C.den * (C.w497879 * C.w982453 * 2 ^ g * 2 ^ g + 1),
    fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2, ?_, ?_, fun i => w326829 (w114966 i) w633919,
    Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => hC.2.2.2 _ _ _ i, fun a => (e a).2, ?_⟩
  ·
    refine (Fintype.card_subtype_le _).trans ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc C.w497879 * (C.w982453 * m) ≤ g * (g * g) := by gcongr <;> omega
      _ = g ^ 3 := by ring
  ·
    have hlt : g < 2 ^ g := Nat.lt_two_pow_self
    have hX1 : 1 ≤ 2 ^ g * 2 ^ g * 2 ^ g * 2 ^ g := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h5 : 5 * g + 1 ≤ G' g := le_trans (by linarith) w417284
    calc C.den * (C.w497879 * C.w982453 * 2 ^ g * 2 ^ g + 1)
        ≤ 2 ^ g * (2 ^ g * 2 ^ g * 2 ^ g * 2 ^ g + 2 ^ g * 2 ^ g * 2 ^ g * 2 ^ g) := by
          gcongr <;> omega
      _ = 2 ^ (5 * g + 1) := by ring
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) h5
  ·
    intro F _ _ z hz
    have hmem : ∀ {s : ℕ} {y : P.K}, w913216 s P.x y → s ≤ G' g → y ∈ z.A :=
      fun hy hs => hz _ (w326829 hy hs)
    have hx : ∀ b, P.x b ∈ z.A := fun b => hmem (w523247 P b) w313712
    have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => hmem (w462380 (w523247 P b)) w313712
    have hf : ∀ i, f i ∈ z.A := fun i => hmem (w114966 i) w633919
    have hfi : (f i₀)⁻¹ ∈ z.A := hmem (w462380 (w114966 i₀)) w633919
    have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A :=
      hmem (w462380 (w968304 (hP.2.2.2 j₀))) w839725
    have w812727 : ∀ t a l, P.w965591 (C.u t a l) ∈ z.A := fun t a l => hmem (w513829 t a l) w417284
    have hJi : ∀ t a l, (P.w965591 (C.u t a l))⁻¹ ∈ z.A :=
      fun t a l => hmem (w462380 (w513829 t a l)) w417284
    have hum : ∀ t a l i, C.u t a l i ∈ z.A := fun t a l i => hmem (hC.2.2.2 t a l i) w839725
    have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A :=
      fun t a l i => hmem (w462380 (hC.2.2.2 t a l i)) w839725
    have hy : z.val (f i₀) ≠ 0 := (v122144 z (hf i₀) hfi hi₀).2
    choose w001921 w020604 w295084 hbF huF using fun w : FinitePlace F =>
      w792380 P C z hx hxi hf w812727 hum hui hy
        (R := C.den * (C.w497879 * C.w982453 * 2 ^ g * 2 ^ g + 1)) (Dvd.intro _ rfl) w
    choose w204303 aI w249795 w577920 using fun w : InfinitePlace F =>
      w181948 P C z hx hxi hf w812727 hy
        (R := C.den * (C.w497879 * C.w982453 * 2 ^ g * 2 ^ g + 1))
        (Lr := 2 ^ g) (w859874 := 2 ^ g) w
        (fun t ξ hξ => (w371948 w ξ hξ _).trans (Nat.cast_le.2 (hC.2.1 t).2.2))
        (fun t i a ξ hξ =>
          (w371948 w ξ hξ _).trans (Nat.cast_le.2 (hC.2.2.1 t i a).2))
        (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ C.den_pos))
    refine ⟨fun h => hy (congrFun h i₀), fun a => (v122144 z (w812727 _ _ _) (hJi _ _ _) (e a).2).2,
      fun a i => (v122144 z (hum _ _ _ _) (hui _ _ _ _) (C.unit _ _ _ i).1).2, ⟨j₀, ?_⟩,
      fun l w => e.symm ⟨(w204303 w, aI w, l), w249795 w l⟩, fun l w => e.symm ⟨(w001921 w, w020604 w, l), w295084 w l⟩,
      ?_, ?_, ?_⟩
    · rw [← (w921950 z P.x hx (P.g j₀)).2]
      exact (v122144 z (w921950 z P.x hx (P.g j₀)).1 hgi w095346).2
    · intro w i
      simpa only [Equiv.apply_symm_apply] using w577920 w i
    · intro w i
      simpa only [Equiv.apply_symm_apply] using hbF w i
    · intro w hR hM l i
      simpa only [Equiv.apply_symm_apply] using huF w hR hM l i

end w439130.V.v817492

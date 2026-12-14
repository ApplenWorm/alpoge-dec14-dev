module
public import P.M34581
public import P.M03396
public import P.M81379

@[expose] public section

noncomputable section
namespace w439130.V.w618655.w798481
open w351061 NumberField MvPolynomial w439130.V.w874488 w439130.V.w874488.v798222 w439130.V.w618655.Field
open w439130.w966260.w930355 (w526300 w187810 w423254 w289370 w856059 w192587
  w748342 w473754 w775602)

section w057328
variable {G : ℕ → ℕ}

private theorem w424165 (hG : w767388 G) (b : ℕ) : 4 * b + 4 ≤ G b ∧ 2 ^ b ≤ G b ∧ 3 ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ b ≤ (b + 2) ^ (b + 2) :=
    (Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h4 : 4 * b + 4 ≤ G b := le_trans (by nlinarith) (h2.trans (hG.2 b))
  exact ⟨h4, h3.trans (hG.2 b), by omega⟩

private theorem w099632 (hG : w767388 G) : id ≤ G := fun b => by
  have := (w424165 hG b).1
  simp only [id]
  omega

private theorem w496146 (hG : w767388 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (w099632 hG) hij b

private theorem w758356 (hG : w767388 G) {b : ℕ} (hb : 1 ≤ b) : 100 * G b ^ 5 ≤ G (G b) := by
  set a := G b
  have ha : 27 ≤ a := le_trans (by norm_num)
    ((Nat.pow_le_pow_left (show 3 ≤ b + 2 by omega) 3).trans
      ((Nat.pow_le_pow_right (by omega) (show 3 ≤ b + 2 by omega)).trans (hG.2 b)))
  have h7 : (a + 2) ^ 7 ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : a ^ 5 ≤ (a + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have h2 : 100 ≤ (a + 2) ^ 2 := by nlinarith
  calc 100 * a ^ 5 ≤ (a + 2) ^ 2 * (a + 2) ^ 5 := Nat.mul_le_mul h2 h5
    _ = (a + 2) ^ 7 := by ring
    _ ≤ G a := h7.trans (hG.2 a)

end w057328

section w991617

private theorem w586498 {σ : Type} {g h : ℕ} {p : MvPolynomial σ ℤ} (hp : v992012 g p)
    (hgh : g ≤ h) : v992012 h p :=
  ⟨hp.1.trans hgh, hp.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ}
    (hx : w854558 g y x) (hgh : g ≤ h) : w854558 h y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, w586498 hb hgh, he⟩

private theorem w701293 {τ K : Type} [CommRing K] [Nontrivial K] (y : τ → K) {x : K}
    {c : ℤ} (hc : c.natAbs ≤ 1) (hx : x = c) : w854558 1 y x := by
  refine ⟨X none - C c, fun h => ?_, ⟨?_, ?_⟩, by simp [hx]⟩
  · have := congrArg totalDegree (sub_eq_zero.1 h)
    rw [totalDegree_X, totalDegree_C] at this
    exact one_ne_zero this
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_X _).le
    · rw [totalDegree_C]; exact Nat.zero_le _
  · change w526300 (X none - C c) ≤ 2 ^ 1
    rw [sub_eq_add_neg]
    refine (w187810 _ _).trans ?_
    rw [w423254, X, C_apply, w289370, w289370]
    simp only [Int.natAbs_one]
    omega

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

section Laws
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private def w198646 (P : Pair) (T : Fin P.n → Fin (P.M + 1))
    (hT : AlgebraicIndependent ℚ (P.x ∘ T)) : w198150 where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := hT

private theorem w794293 (hL : v074912.v602443 G) (hT : AlgebraicIndependent ℚ (P.x ∘ T)) {h : ℕ}
    {a : P.K} (ha : w854558 h (P.x ∘ T) a) : w854558 (G h) (P.x ∘ T) a⁻¹ :=
  (hL.1 (w198646 P T hT) h a a ha ha).2.2.2.1

private theorem w113298 (hL : v074912.v602443 G) (hT : AlgebraicIndependent ℚ (P.x ∘ T)) {h : ℕ}
    {a b : P.K} (ha : w854558 h (P.x ∘ T) a) (hb : w854558 h (P.x ∘ T) b) :
    w854558 (G h) (P.x ∘ T) (a * b) :=
  (hL.1 (w198646 P T hT) h a b ha hb).2.1

private theorem w390613 (hL : v074912.v602443 G) (hT : AlgebraicIndependent ℚ (P.x ∘ T))
    {h : ℕ} {ι : Type} {w : ι → P.K} {x : P.K} (hw : ∀ l, w854558 h (P.x ∘ T) (w l))
    (hx : w913216 h w x) : w854558 (G h) (P.x ∘ T) x :=
  (hL.2.1 (w198646 P T hT) h ι).1 w x hw hx

private theorem v815322 {g : ℕ} (hP : w260337 g P T) : P.n ≤ g + 1 := by
  have h := Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  simp only [Fintype.card_fin] at h
  have := hP.1
  omega

private theorem w533009 (hG : w767388 G) (hL : v074912.v602443 G) {g : ℕ}
    (hP : w260337 g P T) (hD : w360299 P T) (v : Fin P.n → P.K)
    (w573381 : ∀ i, w854558 (G g) (P.x ∘ T) (v i)) :
    w854558 (G^[4] g) (P.x ∘ T) (P.w965591 v) := by
  have hn : P.n ≤ G g := (v815322 hP).trans (by have := (w424165 hG g).1; omega)
  have w197245 : ∀ i j, w854558 (G (G g)) (P.x ∘ T) (P.w107538 j (v i)) := fun i j => by
    refine hL.2.2.2.2.2.2.2.1 (w198646 P T hP.2.1) (G g) (P.w107538 j) (v i)
      ⟨(Fintype.card_fin P.n).trans_le hn, (Fintype.card_fin P.n).trans_le hn, fun l => ?_⟩ (w573381 i)
    refine w968506 (w701293 _ (c := if (show Fin P.n from l) = j then 1 else 0)
      (by split_ifs <;> simp) ?_) (by have := (w424165 hG g).2.2; omega)
    change P.w107538 j (P.x (T l)) = _
    rw [hD l j]
    split_ifs <;> simp <;> rfl
  have w023342 : ∀ i j, w854558 (G (G (G g))) (P.x ∘ T)
      (Matrix.of (fun i j => P.w107538 j (v i) / v i) i j) := fun i j => by
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact w113298 hL hP.2.1 (w197245 i j) (w794293 hL hP.2.1 (w573381 i))
  exact (hL.2.1 (w198646 P T hP.2.1) (G (G (G g))) (Fin P.n)).2 _
    (by simpa using hn.trans (w496146 hG (show 1 ≤ 3 by norm_num) g)) w023342

private theorem w741180 (hG : w767388 G) (hL : v074912.v602443 G) {g : ℕ}
    (hP : w260337 g P T) (hD : w360299 P T) {m k N : ℕ} {f : Fin N → P.K}
    (C : w874488.v748001 P m k f) (hC : w855163 g C) (i : Fin N) :
    w854558 (G^[5] g) (P.x ∘ T) (f i) := by
  classical
  have hT := hP.2.1
  obtain ⟨t, ht, hst⟩ : ∃ t ∈ Finset.univ.filter (fun t => C.w667821 t = 0),
      w806722 P 0 (C.r t * C.s t) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [C.partition 0]; exact Nat.cast_ne_zero.2 C.den_pos.ne')
  have hs : w806722 P (C.w667821 t) (C.s t) ≠ 0 := by
    rw [(Finset.mem_filter.1 ht).2]
    unfold w806722 at hst ⊢
    rw [map_mul] at hst
    exact right_ne_zero_of_mul hst
  have w394784 : G g ≤ G^[4] g := w496146 hG (show 1 ≤ 4 by norm_num) g
  have w504046 : g ≤ G^[4] g := (w099632 hG g).trans w394784
  have w202164 : 4 * g ≤ G^[4] g := (by have := (w424165 hG g).1; omega : 4 * g ≤ G g).trans w394784
  let W : Option (Fin (P.M + 1)) ⊕ (Fin C.w982453 × Fin m) → P.K :=
    Sum.elim (fun o => o.elim (P.x (C.w667821 t)) fun j => P.x j / P.x (C.w667821 t))
      fun q => P.w965591 (C.u t q.1 q.2)
  have hW : ∀ l, w854558 (G^[4] g) (P.x ∘ T) (W l) := by
    rintro ((_ | j) | ⟨a, l⟩)
    · exact w968506 (hP.2.2.1 (C.w667821 t)) w504046
    · change w854558 _ _ (P.x j / P.x (C.w667821 t))
      rw [div_eq_mul_inv]
      exact w968506 (w113298 hL hT (w968506 (hP.2.2.1 j) (w099632 hG g))
        (w794293 hL hT (hP.2.2.1 (C.w667821 t))))
        (w496146 hG (show 2 ≤ 4 by norm_num) g)
    · exact w533009 hG hL hP hD _ fun i =>
        w390613 hL hT hP.2.2.1 (hC.2.2.2 t a l i)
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
  refine Function.iterate_succ_apply' G 4 g ▸ w390613 hL hT hW ⟨_, _,
    w586498 (⟨w795580.trans (by have := hC.1; omega), w239942.trans ?_⟩ : v992012 (4 * g) _) w202164,
    w586498 (w903527 (Sum.inl ∘ some) (hC.2.1 t).1) w504046, ?_, ?_⟩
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

end Laws

theorem w528527 : w805485 := by
  classical
  intro G G' w922230 hL g P T m k N f C hf hP hD hC
  have hG := w922230.1
  have hT := hP.2.1
  have w378092 : ∀ {i x}, i ≤ 99 → w854558 (G^[i] g) (P.x ∘ T) x → w854558 (G' g) (P.x ∘ T) x :=
    fun hi hx => w968506 hx ((w496146 hG hi g).trans (w922230.2 g))
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by simpa using Function.ne_iff.1 hf
  obtain ⟨j₀, w095346⟩ := P.proper
  have hu : ∀ t a l i, w854558 (G g) (P.x ∘ T) (C.u t a l i) :=
    fun t a l i => w390613 hL hT hP.2.2.1 (hC.2.2.2 t a l i)
  have w513829 : ∀ t a l, w854558 (G^[4] g) (P.x ∘ T) (P.w965591 (C.u t a l)) :=
    fun t a l => w533009 hG hL hP hD _ (hu t a l)
  set a := G g with ha
  have hga : 4 * g + 4 ≤ a := (w424165 hG g).1
  have w536068 : 2 ^ g ≤ a := (w424165 hG g).2.1
  have w350689 : 1 ≤ a := by omega
  have hcb := hC.1
  have hpb := hP.1
  have hna : P.n ≤ a := (v815322 hP).trans (by omega)
  have hgg : 100 * a ^ 5 ≤ G' g :=
    (w758356 hG (by have := C.den_pos; omega)).trans
      ((w496146 hG (show 2 ≤ 99 by norm_num) g).trans (w922230.2 g))
  have w147580 : a ≤ a ^ 5 := le_self_pow₀ w350689 (by norm_num)
  have w329684 : a ^ 3 ≤ a ^ 5 := Nat.pow_le_pow_right w350689 (by norm_num)
  have w238474 : a ^ 4 ≤ a ^ 5 := Nat.pow_le_pow_right w350689 (by norm_num)
  let e := (Fintype.equivFin
    {q : Fin C.w497879 × Fin C.w982453 × Fin m // P.w965591 (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  let gen : (Fin (P.M + 1) ⊕ Fin (P.M + 1)) ⊕ (Fin N ⊕ Bool) ⊕
      ((Fin C.w497879 × Fin C.w982453 × Fin m) ⊕ (Fin C.w497879 × Fin C.w982453 × Fin m)) ⊕
      ((Fin C.w497879 × Fin C.w982453 × Fin m × Fin P.n) ⊕
        (Fin C.w497879 × Fin C.w982453 × Fin m × Fin P.n)) → P.K :=
    Sum.elim (Sum.elim P.x fun b => (P.x b)⁻¹) <|
      Sum.elim (Sum.elim f fun c => bif c then (f i₀)⁻¹ else (aeval P.x (P.g j₀))⁻¹) <|
        Sum.elim
          (Sum.elim (fun q => P.w965591 (C.u q.1 q.2.1 q.2.2))
            fun q => (P.w965591 (C.u q.1 q.2.1 q.2.2))⁻¹)
          (Sum.elim (fun q => C.u q.1 q.2.1 q.2.2.1 q.2.2.2)
            fun q => (C.u q.1 q.2.1 q.2.2.1 q.2.2.2)⁻¹)
  refine ⟨_, C.den * (C.w497879 * C.w982453 * 2 ^ g * 2 ^ g + 1),
    fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2, Finset.univ.image gen, ?_, ⟨?_, ?_⟩,
    fun i => Finset.mem_image.2 ⟨.inr (.inl (.inl i)), Finset.mem_univ _, rfl⟩,
    Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => hC.2.2.2 _ _ _ i, fun a => (e a).2, ?_⟩
  ·
    have hn : Fintype.card {q : Fin C.w497879 × Fin C.w982453 × Fin m //
        P.w965591 (C.u q.1 q.2.1 q.2.2) ≠ 0} ≤ a * (a * a) := by
      refine (Fintype.card_subtype_le _).trans ?_
      simp only [Fintype.card_prod, Fintype.card_fin]
      gcongr <;> omega
    have hR : C.den * (C.w497879 * C.w982453 * 2 ^ g * 2 ^ g + 1) ≤ a * (a * a * a * a + 1) := by
      gcongr <;> omega
    have : a * (a * a) = a ^ 3 := by ring
    have : a * (a * a * a * a + 1) = a ^ 5 + a := by ring
    linarith
  ·
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    calc _ ≤ (a + a) + ((a + 2) + ((a * (a * a) + a * (a * a)) +
          (a * (a * (a * a)) + a * (a * (a * a))))) := by gcongr <;> omega
      _ ≤ 100 * a ^ 5 := by
        have : a * (a * a) = a ^ 3 := by ring
        have : a * (a * (a * a)) = a ^ 4 := by ring
        nlinarith
      _ ≤ G' g := hgg
  ·
    intro x hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    rcases q with ((b | b) | ((i | (_ | _)) | ((q | q) | (q | q))))
    · exact w378092 (i := 0) (by norm_num) (hP.2.2.1 b)
    · exact w378092 (i := 1) (by norm_num) (w794293 hL hT (hP.2.2.1 b))
    · exact w378092 (by norm_num) (w741180 hG hL hP hD C hC i)
    · refine w378092 (i := 2) (by norm_num) (w794293 hL hT (w390613 hL hT hP.2.2.1
        ⟨P.g j₀, 1, hP.2.2.2 j₀, ⟨by simp, ?_⟩, by simp, by simp⟩))
      change w526300 (1 : MvPolynomial (Fin (P.M + 1)) ℤ) ≤ 2 ^ g
      rw [w775602]
      exact Nat.one_le_two_pow
    · exact w378092 (i := 6) (by norm_num)
        (w794293 hL hT (w741180 hG hL hP hD C hC i₀))
    · exact w378092 (by norm_num) (w513829 _ _ _)
    · exact w378092 (i := 5) (by norm_num) (w794293 hL hT (w513829 _ _ _))
    · exact w378092 (i := 1) (by norm_num) (hu _ _ _ _)
    · exact w378092 (i := 2) (by norm_num) (w794293 hL hT (hu _ _ _ _))
  ·
    intro F _ _ z w906547
    have mem : ∀ q, gen q ∈ z.A := fun q => w906547 _ (Finset.mem_image_of_mem gen (Finset.mem_univ q))
    have hx : ∀ b, P.x b ∈ z.A := fun b => mem (.inl (.inl b))
    have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => mem (.inl (.inr b))
    have hf : ∀ i, f i ∈ z.A := fun i => mem (.inr (.inl (.inl i)))
    have hfi : (f i₀)⁻¹ ∈ z.A := mem (.inr (.inl (.inr true)))
    have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A := mem (.inr (.inl (.inr false)))
    have w812727 : ∀ t a l, P.w965591 (C.u t a l) ∈ z.A :=
      fun t a l => mem (.inr (.inr (.inl (.inl (t, a, l)))))
    have hJi : ∀ t a l, (P.w965591 (C.u t a l))⁻¹ ∈ z.A :=
      fun t a l => mem (.inr (.inr (.inl (.inr (t, a, l)))))
    have hum : ∀ t a l i, C.u t a l i ∈ z.A :=
      fun t a l i => mem (.inr (.inr (.inr (.inl (t, a, l, i)))))
    have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A :=
      fun t a l i => mem (.inr (.inr (.inr (.inr (t, a, l, i)))))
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

end w439130.V.w618655.w798481

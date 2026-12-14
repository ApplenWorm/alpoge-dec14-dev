module
public import P.M79378
public import P.M56522

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, w523590 (k o) (K o)] {σ : v088177}
  [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.w380327 → B[X][Y]}

namespace v088177

omit [∀ o, CharZero (k o)] in
private theorem w188237 {R : Type} [CommRing R] (N' : σ.w380327 → R[X][Y]) (M : Fin 2 → R[X][Y]) {d : ℕ}
    (T : Fin 2 × v126896 d → R) :
    ∑ l : Fin 2 × v126896 d, T l • (σ.w626054 N' (σ.base l.1) d
        (monomial l.2.1.2.val (monomial l.2.1.1.val 1)) * M l.1) =
      ∑ b, σ.w626054 N' (σ.base b) d (w548488 fun q => T (b, q)) * M b := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [w027930, w626054, w074764, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mul_assoc]
  rfl

omit [∀ o, CharZero (k o)] in
private theorem w464536 {F L : Type} [Field F] [Field L] [Algebra F L] {x y : L}
    {G' : σ.Γ → F[X][Y]} {N' : σ.w380327 → F[X][Y]} (h : σ.w163507 x y G' N') (c : σ.Γ) (j : Fin 3) :
    σ.w462496 x y G' N' c j / σ.w462496 x y G' N' c 0 * aevalAeval x y (N' (σ.s c 0)) =
      aevalAeval x y (N' (σ.s c j)) := by
  have h1 := h.w761204.2.2
  have h2 : aevalAeval x y (N' (σ.s c 0)) ≠ 0 := by
    intro e
    apply h.ne_zero c
    simp only [w462496, w777204, w916766, e, zero_div]
  simp only [w462496, w777204, w916766]
  field_simp

omit [∀ o, CharZero (k o)] in
private theorem w058200 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {G' : σ.Γ → R[X][Y]}
    {N' : σ.w380327 → R[X][Y]} {c : σ.Γ} {w : ℕ} {u u' : R[X][Y]} (hT : σ.v601116 G' N' c w u u') :
    σ.v601116 (fun c => (G' c).map (mapRingHom f)) (fun s => (N' s).map (mapRingHom f)) c w
      (u.map (mapRingHom f)) (u'.map (mapRingHom f)) := by
  have := Polynomial.map_dvd (mapRingHom f) hT
  simpa only [v601116, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, derivative_map,
    w328116, w894855, w085392] using this

omit [∀ o, CharZero (k o)] [∀ o, IsAlgClosed (k o)] in
private theorem w141845 (hB : v140110 ev) {G' : σ.Γ → B[X][Y]} {N' : σ.w380327 → B[X][Y]} {c : σ.Γ}
    {w : ℕ} {u u' : B[X][Y]} (hG : (G' σ.w827718).Monic)
    (h : ∀ o, σ.v601116 (fun c => (G' c).map (mapRingHom (ev o))) (fun s => (N' s).map (mapRingHom (ev o))) c
      w (u.map (mapRingHom (ev o))) (u'.map (mapRingHom (ev o)))) :
    σ.v601116 G' N' c w u u' := by
  refine hB.v375454 hG fun o => ?_
  have := h o
  simpa only [v601116, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, derivative_map,
    w328116, w894855, w085392] using this

omit [∀ o, CharZero (k o)] in
private theorem w359069 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (a : Fin (n + 1) × Fin (n - 1)) : (w460232 R n a).map (mapRingHom f) = w460232 S n a := by
  simp [w460232]

theorem w983577.w078645 (h : σ.w983577 ev ξ υ G N) (hB : v140110 ev) :
    ∃ u : Fin 2 → B[X][Y], (∀ j, σ.w086522 ev ξ υ G 40 (u j)) ∧
      G σ.w827718 ∣ N (σ.s (σ.base 1) 0) ^ 19 - (u 0 * N (σ.s σ.w827718 0) ^ 9 +
        u 1 * (N (σ.s σ.w827718 0) ^ 8 * derivative (G σ.w827718) ^ (4 * σ.w095456))) := by
  obtain ⟨u, hu, hdvd⟩ := h.w160280 hB (J := Fin 2) (w := fun _ => 40) (fun _ => by norm_num)
    (N (σ.s (σ.base 1) 0) ^ 19)
    ![N (σ.s σ.w827718 0) ^ 9, N (σ.s σ.w827718 0) ^ 8 * derivative (G σ.w827718) ^ (4 * σ.w095456)]
    fun o => by
      obtain ⟨α, hα, γ, hγ, e⟩ := (h o).w078645
      refine ⟨![α, γ], fun j => by fin_cases j <;> assumption, ?_⟩
      have hy := (h o).w915059.w761204.2.2
      simp only [w462496, w777204, w916766] at e hy
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Polynomial.map_pow, Polynomial.map_mul, map_pow, map_mul, derivative_map] at e hy ⊢
      set y := aevalAeval (ξ o) (υ o) ((derivative (G σ.w827718)).map (mapRingHom (ev o)))
      have e2 : aevalAeval (ξ o) (υ o) ((N (σ.s (σ.base 1) 0)).map (mapRingHom (ev o))) ^ 19 =
          (y ^ (4 * σ.w095456)) ^ 19 * (α * (aevalAeval (ξ o) (υ o) ((N (σ.s σ.w827718 0)).map
            (mapRingHom (ev o))) / y ^ (4 * σ.w095456)) ^ 9 + γ * (aevalAeval (ξ o) (υ o)
            ((N (σ.s σ.w827718 0)).map (mapRingHom (ev o))) / y ^ (4 * σ.w095456)) ^ 8) := by
        rw [← e, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hy))]
      rw [e2]
      field_simp
      ring
  refine ⟨u, hu, ?_⟩
  convert hdvd using 2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem w983577.w483252 (h : σ.w983577 ev ξ υ G N) (hB : v140110 ev)
    (hN : ∀ s, w856334 (σ.wt s * σ.w095456 ^ 2) (N s)) (hinf : σ.w762517 G N) :
    ∃ x : σ.w420227 → B, Core x ∧ w399135 x = G ∧ w872776 x = N := by
  classical
  have w295639 := fun c => h.v730958 hB c
  have hreg : ∀ s, σ.w086522 ev ξ υ G (σ.wt s) (N s) := fun s => ⟨hN s, fun o => (h o).mem s⟩
  choose w468180 w594998 using fun c s => h.w023067 hB c (σ.w123263 s) (hreg s)
  let w733580 : ∀ c s, v126896 (σ.wt s * σ.w095456 ^ 2) → B := fun c s =>
    if c = σ.w827718 then w984790 _ (N s) else w468180 c s
  have w921441 : ∀ s, w548488 (w733580 σ.w827718 s) = N s := fun s => by
    simp only [w733580, ↓reduceIte]
    exact w412945 (hN s)
  have hT : ∀ c s, σ.v601116 G N c (σ.wt s) (N s) (w548488 (w733580 c s)) := by
    intro c s
    by_cases hc : c = σ.w827718
    · rw [hc, w921441]
      exact w141845 hB (w295639 _).1 fun o => ((h o).w915059.w531301 σ.w827718 _
        ((hN s).map _)).2 ((h o).w915059.w971974 _ _).symm
    · simp only [w733580, hc, ↓reduceIte]
      exact w594998 c s
  have w107972 : ∀ o c s, σ.w777204 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) (σ.wt s)
      ((N s).map (mapRingHom (ev o))) = σ.w598524 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
        (fun s => (N s).map (mapRingHom (ev o))) c (σ.wt s) ((w548488 (w733580 c s)).map (mapRingHom (ev o))) :=
    fun o c s => ((h o).w915059.w531301 c _ ((w096936 _).map _)).1 (w058200 _ (hT c s))
  have hunit : ∀ c, ∃ A : v126896 (σ.w095456 + 8) → B, G c ∣ derivative (G c) ^ (4 * σ.w095456 + 1) -
      w548488 (w733580 c (σ.s c 0)) * w548488 A := by
    intro c
    refine hB.v946883 (w295639 c).1 (LinearMap.mulLeft B (w548488 (w733580 c (σ.s c 0))))
      (fun o => LinearMap.mulLeft (k o) ((w548488 (w733580 c (σ.s c 0))).map (mapRingHom (ev o))))
      (fun o q => by simp [Polynomial.map_mul]) fun o => ?_
    have e1 := w107972 o c (σ.s c 0)
    have e2 := congrArg (fun w => σ.w598524 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
      (fun s => (N s).map (mapRingHom (ev o))) c w ((w548488 (w733580 c (σ.s c 0))).map (mapRingHom (ev o))))
      (σ.w778034 c 0)
    have w694113 := congrArg (fun w => σ.w777204 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) w
      ((N (σ.s c 0)).map (mapRingHom (ev o)))) (σ.w778034 c 0)
    obtain ⟨V, hV, w672845⟩ := (h o).w168040 c
      (u := (w548488 (w733580 c (σ.s c 0))).map (mapRingHom (ev o))) (by
        simp only [w462496]
        rw [← w694113, e1, e2])
    refine ⟨V, hV, ?_⟩
    simpa [Polynomial.map_pow, derivative_map] using w672845
  have hirr : ∀ c, ∃ L : Fin (σ.w095456 + 1) × Fin (σ.w095456 - 1) → v126896 (4 * σ.w095456) → B,
      w693289 L fun a => w134753 (G c) (derivative (G c)) (w460232 B σ.w095456 a) %ₘ G c := by
    intro c
    obtain ⟨hm, -, hG, hG'⟩ := w295639 c
    refine hB.w160912 hm hG'
      (fun a => (hG.w134753 hG.v367928 (w514267 a)).mono ?_) fun o t ht => ?_
    · have := σ.w234588
      omega
    · simp only [← w206193, w359069, ← derivative_map] at ht
      exact ((h o).w667821 c).w284285.w160329 ((h o).natDegree_eq c) t ht
  have hnz : ∀ c, ∃ L : Unit → v126896 (4 * σ.w095456 ^ 3) → B,
      w693289 L fun _ => (N (σ.s c 0) * σ.w673880 G N c) %ₘ G σ.w827718 := by
    intro c
    obtain ⟨hm, -, -, hG'⟩ := w295639 σ.w827718
    have h4 : ∀ j, w856334 (4 * σ.w095456 ^ 2) (N (σ.s c j)) := fun j => by
      have := hN (σ.s c j)
      rwa [σ.w778034] at this
    refine hB.w160912 hm hG'
      (fun _ => ((h4 0).mul (w856334.w853463 (h4 0) (h4 1) (h4 2) (σ.w095456 - 1)
        (derivative (G c)))).mono ?_) fun o t ht => ?_
    · obtain ⟨m, hm'⟩ : ∃ m, σ.w095456 = m + 1 := ⟨σ.w095456 - 1, by have := σ.w234588; omega⟩
      rw [hm', Nat.add_sub_cancel]
      exact le_of_eq (by ring)
    · have hp := (h o).w915059
      have h0 := hp.w761204.1.w316870.2 ht
      simp only [Finset.univ_unique, Finset.sum_singleton, map_smul] at h0
      funext a
      rcases smul_eq_zero.1 h0 with h1 | h1
      · exact h1
      · exfalso
        apply ((h o).w667821 c).w161028
        rw [← hp.w237724 c]
        simp only [w777204, w916766, w894855, ← Polynomial.map_mul, h1, zero_div]
  have hcov : ∀ b j, ∃ T : Fin 2 × v126896 (3 * σ.w095456 + 1) → B,
      G σ.w827718 ∣ N (σ.s (σ.base b) j) ^ (4 * σ.w095456 + 1) - ∑ b', σ.w626054 N (σ.base b')
        (3 * σ.w095456 + 1) (w548488 fun q => T (b', q)) *
          (N (σ.s (σ.base b') 0) * σ.w673880 G N (σ.base b')) := by
    intro b j
    refine (hB.w439489 (κ := Unit) (fun _ => (w295639 σ.w827718).1)
      (c := fun _ => N (σ.s (σ.base b) j) ^ (4 * σ.w095456 + 1))
      (fun _ (l : Fin 2 × v126896 (3 * σ.w095456 + 1)) => σ.w626054 N (σ.base l.1) (3 * σ.w095456 + 1)
        (monomial l.2.1.2.val (monomial l.2.1.1.val 1)) *
        (N (σ.s (σ.base l.1) 0) * σ.w673880 G N (σ.base l.1))) fun o => ?_).imp fun T hT' => ?_
    · obtain ⟨A, hA, w672845⟩ := (h o).w193830 (σ.base b) j
      refine ⟨fun l => w984790 _ (A l.1) l.2, fun _ => ?_⟩
      have e := w188237 (d := 3 * σ.w095456 + 1) (fun s => (N s).map (mapRingHom (ev o)))
        (fun b' => (N (σ.s (σ.base b') 0)).map (mapRingHom (ev o)) *
          σ.w673880 (fun c => (G c).map (mapRingHom (ev o))) (fun s => (N s).map (mapRingHom (ev o))) (σ.base b'))
        fun l => w984790 _ (A l.1) l.2
      simp only [w412945 (hA _)] at e
      simp only [Polynomial.map_mul, Polynomial.map_pow, ← w328116, ← w894855, Polynomial.map_monomial,
        coe_mapRingHom, map_one]
      rw [e]
      exact w672845
    · have := hT' ()
      rwa [w188237 N (fun b' => N (σ.s (σ.base b') 0) * σ.w673880 G N (σ.base b'))] at this
  have hbase : ∀ o, σ.w163507 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
      (fun s => (N s).map (mapRingHom (ev o))) := fun o => (h o).w915059
  have w817308 : G σ.w827718 ∣ N (σ.s σ.w827718 1) - C X * N (σ.s σ.w827718 0) := by
    refine hB.v375454 (w295639 _).1 fun o => ?_
    apply (hbase o).w761204.1.w316870.1
    have e := w464536 (hbase o) σ.w827718 1
    have hx := (hbase o).w598979
    simp only [w940468, w125730] at hx
    rw [hx] at e
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_sub, map_mul, Polynomial.map_C, coe_mapRingHom,
      Polynomial.map_X, aevalAeval_X]
    rw [← e, sub_self]
  have w098717 : G σ.w827718 ∣ N (σ.s σ.w827718 2) - Y * N (σ.s σ.w827718 0) := by
    refine hB.v375454 (w295639 _).1 fun o => ?_
    apply (hbase o).w761204.1.w316870.1
    have e := w464536 (hbase o) σ.w827718 2
    have hy := (hbase o).w739604
    simp only [w225255, w949413] at hy
    rw [hy] at e
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_sub, map_mul, Polynomial.map_X, aevalAeval_Y]
    rw [← e, sub_self]
  have w572590 : ∀ c, G σ.w827718 ∣ σ.w626054 N c σ.w095456 (G c) := by
    intro c
    refine hB.v375454 (w295639 _).1 fun o => ?_
    apply (hbase o).w761204.1.w316870.1
    rw [← w328116, w561856 (w464536 (hbase o) c 1) (w464536 (hbase o) c 2)
      ((w295639 c).2.2.1.map _)]
    have := ((h o).w667821 c).w284285.aeval_eq_zero
    simp only [w125730, w949413] at this
    rw [this, mul_zero]
  choose U hU using hunit
  choose w670450 w467514 using hirr
  choose w433119 w452441 using hnz
  choose w268332 w236722 using hcov
  let x : σ.w420227 → B := fun v => match v with
    | .eqn c q => w984790 σ.w095456 (G c) q
    | .num c s q => w733580 c s q
    | .unit c q => U c q
    | .cover b j b' q => w268332 b j (b', q)
    | .irred c a q => w670450 c a q
    | .nonzero c q => w433119 c () q
  have hE : w399135 x = G :=
    funext fun c => w880701 (w295639 c).2.1 (w295639 c).2.2.1
  have w285842 : w872776 x = N := funext w921441
  have w148147 : w197318 x = G σ.w827718 := congrFun hE _
  refine ⟨x, ⟨fun c => ?_, fun c => ?_, fun c => ?_, ?_, ?_, fun c => ?_, fun c s => ?_, fun b j => ?_, ?_⟩,
    hE, w285842⟩
  · rw [hE]
    exact w467514 c
  · rw [hE]
    exact dvd_sub_comm.1 (hU c)
  · rw [hE, w285842, w148147]
    exact w452441 c
  · rw [w285842, w148147]
    exact w817308
  · rw [w285842, w148147]
    exact w098717
  · rw [hE, w285842, w148147]
    exact w572590 c
  · rw [hE, w285842]
    exact hT c s
  · rw [hE, w285842, w148147]
    exact w236722 b j
  · rw [hE, w285842]
    exact hinf

omit [∀ o, IsAlgClosed (k o)] [∀ o, w523590 (k o) (K o)] [∀ o, CharZero (k o)] in
theorem w983577.w738133 {x : σ.w420227 → B} (h : σ.w983577 ev ξ υ (w399135 x) (w872776 x))
    (hB : v140110 ev) {α : Type} [Fintype α] [DecidableEq α] {w d : ℕ} {f : α → σ.w380327} (hf : ∀ a, σ.wt (f a) = w)
    (hd : w * σ.w095456 ^ 2 ≤ d)
    (hind : ∀ o, LinearIndependent (k o) fun a => σ.w487675 ev ξ υ (w399135 x) o w (w872776 x (f a))) :
    ∃ L : α → v126896 d → B, v754733 x f L := by
  obtain ⟨hm, -, -, hd'⟩ := h.v730958 hB σ.w827718
  refine hB.w160912 hm hd' (fun a => (w315895 x _ _).mono (by rw [hf a]; exact hd))
    fun o t ht => ?_
  have hp := (h o).w915059.w761204
  have key := (hp.1.w174153 hp.2.1 σ.w095456 w
    (∑ a, t a • (w872776 x (f a)).map (mapRingHom (ev o))) 0).2 (by simpa using ht)
  rw [w204041] at key
  funext a
  refine Fintype.linearIndependent_iff.1 (hind o) t ?_ a
  simpa [w487675, w777204, w916766] using key

end v088177

end w439130.w250134

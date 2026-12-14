import P.M60787

noncomputable section

namespace w439130.w376741

open Classical w439130.w469703 w439130.w057554 IntermediateField


namespace w846919

theorem w795366 {γ γ' : Γ} (h0 : γ ≠ 0) (h1 : γ' ≠ 0) (hl : w553964 γ = w553964 γ')
    (ho : w875373 γ = w875373 γ') : γ = γ' := by
  unfold w553964 at hl
  unfold w875373 at ho
  rw [dif_neg h0, dif_neg h1] at hl ho
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_unzero h1]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by linarith)

theorem w577519 {A A' M len : ℝ} {o : ℤ} (hlen : 0 < len) (h1 : A' = A - len * o)
    (h2 : A' ≤ M) (h3 : A = M) : 0 ≤ o := by
  have h4 : (0 : ℝ) ≤ len * o := by linarith
  have h5 : (0 : ℝ) ≤ (o : ℝ) := by
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_neg_of_pos_of_neg hlen hneg]
  exact_mod_cast h5

theorem w444643 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (P : C.V → Prop)
    (hP : ∀ x d x' d', C.Edge ⟨x, d⟩ ⟨x', d'⟩ → P x → P x') (x0 : C.V) (h0 : P x0) (x : C.V) :
    P x := by
  have back : ∀ z, Relation.ReflTransGen (fun y z => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) C.root z →
      P z → P C.root := by
    intro z h
    induction h with
    | refl => exact id
    | tail _ hbc ih =>
      intro hz
      obtain ⟨d, d', he⟩ := hbc
      exact ih (hP _ _ _ _ (C.symm _ _ he) hz)
  have key : ∀ y z, Relation.ReflTransGen (fun y z => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) y z →
      P y → P z := by
    intro y z h
    induction h with
    | refl => exact id
    | tail _ hbc ih =>
      intro hy
      obtain ⟨d, d', he⟩ := hbc
      exact hP _ _ _ _ he (ih hy)
  exact key _ _ (C.conn x) (back _ (C.conn x0) h0)

theorem w355255 {X : Γ} (hX : X ≠ 0) (w911548 : w875373 X = 0) :
    X ^ 2 ≠ 0 ∧ w875373 (X ^ 2) = 0 := by
  refine ⟨pow_ne_zero 2 hX, ?_⟩
  have e : ∀ m : Multiplicative (ℝ ×ₗ ℤ),
      w875373 (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
    intro m
    unfold w875373
    rw [dif_neg WithZero.coe_ne_zero]
    rfl
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp hX
  rw [← WithZero.coe_pow, e, toAdd_pow]
  rw [e] at w911548
  change -((2 • ofLex (Multiplicative.toAdd m)).2) = 0
  rw [Prod.smul_snd]
  have h2 : (ofLex (Multiplicative.toAdd m)).2 = 0 := by linarith
  rw [h2]
  simp

theorem w069671 (hT : v108580) (hE : w156162) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => w982453 D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : w897359 D a)
    (X : Γ) (hX : X ≠ 0) (w911548 : w875373 X = 0) (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩)
    (h : w486531 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2) :
    w486531 D (C.S x').w579066 (C.S x').δ0 a (algebraMap K F z) = X ^ 2 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hsq := w355255 hX w911548
  obtain ⟨hδ, len, -, hg⟩ := C.edge _ _ he
  obtain ⟨g, hgt, h1, h2⟩ := (hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a
    (algebraMap K F z) hz' ha (fun g hg' => (hg g hg').2.2)).1 _ (Set.mem_insert _ _)
  have w316762 : (C.S x).w d g = X ^ 2 := h1.symm.trans h
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, map_zero] at w316762
    exact hsq.1 w316762.symm
  obtain ⟨ho, hl, -⟩ := hg g hgt
  have hd' : w486531 D ((C.S x').w d') ((C.S x').δ d') a (algebraMap K F z) = X ^ 2 := by
    have w472162 : (C.S x).δ d = (C.S x').δ d' := hδ
    rw [← w472162, h2]
    apply w795366 (((C.S x').w d').ne_zero_iff.mpr hg0) hsq.1
    · rw [hl, w316762, hsq.2]
      simp
    · rw [ho, w316762, hsq.2]
      simp
  obtain ⟨w183632, hdir⟩ := hT K F D (C.S x') a z X hz ha
  obtain ⟨-, hlg, -⟩ := hdir d'
  obtain ⟨w586492, -, h3, -⟩ := (hE K F D (C.S x').w579066 (C.S x').w579066 (C.S x').δ0 a (algebraMap K F z)
    hz' ha (fun _ _ => Iff.rfl)).1 _ (Set.mem_insert _ _)
  apply w795366 w183632 hsq.1
  · rw [← hlg, hd']
  · rw [h3, (C.S x').w342915, hsq.2]

theorem w859633 (hE : w156162) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => w982453 D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : w897359 D a)
    (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩) (q : Fin 3 × Bool) :
    w022940 D ((C.S x).w d) ((C.S x).δ d) (v157470 a (algebraMap K F z) q) ↔
      w022940 D ((C.S x').w d') ((C.S x').δ d') (v157470 a (algebraMap K F z) q) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hδ, len, -, hg⟩ := C.edge _ _ he
  have hmono := hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a (algebraMap K F z)
    (by rw [← map_pow, hz, map_neg, map_one]) ha (fun g hgt => (hg g hgt).2.2)
  have h := (hmono.2 q).1
  simp only at hδ
  rw [← hδ]
  exact h

theorem w248532 (hC : Choice) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : w897359 D a)
    (htop : Top S a (algebraMap K F z) X) :
    v426013 D S.w579066 S.δ0 a (algebraMap K F z) X ∨ ∃ i, v238800 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  by_cases hr : ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q)
  · right
    obtain ⟨q, hq⟩ := hr
    obtain ⟨-, hc⟩ := hC K F D S.w579066 S.δ0 a (algebraMap K F z) h2 S.w121116 hz' ha q
    obtain ⟨hx, hn, -⟩ := hc hq
    refine ⟨q.1, q.2, hq, ?_, ?_⟩
    · rw [← htop.2.1, hx]; rfl
    · have := htop.2.2.1
      rw [hn] at this
      exact this
  · left
    exact ⟨hr, htop.2.1, htop.2.2.1⟩

theorem w868812 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) : S.w d 2 = S.w579066 2 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have w713276 : (2 : F) ≠ 0 := by
    rw [h2]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  apply w795366
  · exact (Valuation.ne_zero_iff _).mpr w713276
  · exact (Valuation.ne_zero_iff _).mpr w713276
  · exact S.size d 2
  · rw [S.w342915, h2, S.const d 2]

theorem w521617 (hC : Choice) (hT : v108580) (hO : w690398) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : w897359 D a)
    (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (s : Bool) (d : S.Dir)
    (hr : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (i, s))) :
    v238800 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have w682118 : S.w d 2 < 1 := by rw [w868812 S d]; exact h2
  have hex : ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) := by
    by_contra hno
    have hout : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X := ⟨hno, htop.2.1, htop.2.2.1⟩
    exact (hO K F D S a z X hz ha htop hout d).1 ⟨(i, s), hr⟩
  obtain ⟨⟨j, t⟩, hj⟩ := hex
  obtain ⟨s', hs'⟩ := ((hT K F D S a z X hz ha).2 d).2.2 j ⟨t, hj⟩
  have hij : i = j :=
    ((hC K F D (S.w d) (S.δ d) a _ w682118 (S.ap d) hζ ha (j, s')).2 hs').2.2 (i, s) hr
  subst hij
  obtain ⟨hx, hn, -⟩ := (hC K F D S.w579066 S.δ0 a _ h2 S.w121116 hζ ha (i, t)).2 hj
  refine ⟨t, hj, ?_, ?_⟩
  · exact hx.symm.trans htop.2.1
  · exact hn ▸ htop.2.2.1

theorem w873017 (hC : Choice) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : w897359 D a) (i : Fin 3) (d : S.Dir)
    (h : v238800 D (S.w d) (S.δ d) (w002935 (algebraMap K F z) i a) X) :
    w486531 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 := by
  obtain ⟨s, hr, hz2, -⟩ := h
  have w279899 : (2 : F) ≠ 0 := by
    have h2 : algebraMap K F 2 ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
    rwa [map_ofNat] at h2
  have w503105 : S.w d 2 < 1 := by
    have e : S.w d 2 = S.w579066 2 := by
      apply w795366 ((S.w d).ne_zero_iff.2 w279899) (S.w579066.ne_zero_iff.2 w279899) (S.size d 2)
      rw [S.w342915]
      have hc := S.const d 2
      rwa [map_ofNat] at hc
    rw [e]
    have hs := S.small
    simpa using hs
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hx := ((hC K F D (S.w d) (S.δ d) a (algebraMap K F z) w503105 (S.ap d) hζ ha (i, s)).2 hr).1
  rw [hx]
  exact hz2

theorem w453827 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) :
    w553964 (γ * η) = w553964 γ + w553964 η ∧ w875373 (γ * η) = w875373 γ + w875373 η := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hη
  rw [← WithZero.coe_mul]
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.fst_add, Prod.snd_add]
  exact ⟨trivial, by ring⟩

theorem w332646 {γ : Γ} (hγ : γ ≠ 0) (n : ℕ) :
    w553964 (γ ^ n) = n * w553964 γ ∧ w875373 (γ ^ n) = n * w875373 γ := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [pow_zero, h1, w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
      toAdd_one, ofLex_zero, Prod.fst_zero, Prod.snd_zero, CharP.cast_eq_zero, zero_mul,
      neg_zero, and_self]
  | succ n ih =>
    rw [pow_succ, (w453827 (pow_ne_zero n hγ) hγ).1,
      (w453827 (pow_ne_zero n hγ) hγ).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem w933861 {γ η : Γ} {len : ℝ} (h0 : γ = 0 ↔ η = 0) (ho : w875373 η = -w875373 γ)
    (hl : w553964 η = w553964 γ - len * w875373 γ) (hγ : w875373 γ = 0) : η = γ := by
  by_cases hz : γ = 0
  · rw [hz, ← h0.1 hz]
  · refine w795366 (fun h => hz (h0.2 h)) hz ?_ ?_
    · rw [hl, hγ]; simp
    · rw [ho, hγ]; simp

theorem w902324 {w674276 w780643 w305028 w449444 : Γ} {len : ℝ} {n : ℕ} (hn : 0 < n)
    (h1 : w674276 = 0 ↔ w305028 = 0) (w122121 : w875373 w305028 = -w875373 w674276) (w239942 : w553964 w305028 = w553964 w674276 - len * w875373 w674276)
    (h2 : w780643 = 0 ↔ w449444 = 0) (w687105 : w875373 w449444 = -w875373 w780643) (w667311 : w553964 w449444 = w553964 w780643 - len * w875373 w780643)
    (h : w674276 = w780643 ^ n) : w305028 = w449444 ^ n := by
  by_cases hz : w780643 = 0
  · have e : w674276 = 0 := by rw [h, hz, zero_pow hn.ne']
    rw [h1.1 e, h2.1 hz, zero_pow hn.ne']
  · have w527486 : w449444 ≠ 0 := fun e => hz (h2.2 e)
    have w591162 : w674276 ≠ 0 := by rw [h]; exact pow_ne_zero _ hz
    have w387727 : w305028 ≠ 0 := fun e => w591162 (h1.2 e)
    obtain ⟨a1, a2⟩ := w332646 hz n
    obtain ⟨w747348, w583709⟩ := w332646 w527486 n
    refine w795366 w387727 (pow_ne_zero _ w527486) ?_ ?_
    · rw [w239942, w747348, w667311, h, a1, a2]; push_cast; ring
    · rw [w122121, w583709, w687105, h, a2]; ring

theorem w011732 {F : Type} [Field F] {L : List F} {g : F} {N : ℕ} (hN : 1 ≤ N)
    (hg : g ∈ L) : g ∈ w111896 N L := by
  obtain ⟨n, rfl⟩ := List.get_of_mem hg
  refine ⟨fun j => if j = n then 1 else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs
    · simp only [abs_one]; exact_mod_cast hN
    · simp
  · rw [Finset.prod_eq_single n]
    · simp
    · intro b _ hb; simp [hb]
    · simp

theorem w965909 {F : Type} [Field F] {L : List F} {g : F} (hg : g ∈ w111896 20 L) :
    g ∈ w111896 200 L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun j => (he j).trans (by norm_num), rfl⟩

theorem w147270 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (i : Fin 3) :
    w163276 D δ (w002935 ζ i a) ∈ w083519 D δ a ζ := by
  unfold w083519
  refine List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  refine List.mem_flatMap.2 ⟨0, List.mem_finRange 0, ?_⟩
  refine List.mem_append.2 (Or.inl ?_)
  simp [w021641]

theorem w422632 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have w713276 : (2 : F) ≠ 0 := two_ne_zero
  have e : S.w d 2 = S.w579066 2 := by
    refine w795366 ((Valuation.ne_zero_iff _).2 w713276) ((Valuation.ne_zero_iff _).2 w713276)
      (S.size d 2) ?_
    rw [S.w342915 2, h2, S.const d 2]
  rw [e]
  simpa using S.small

theorem w499806 (hC : Choice) (hE : w156162) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => w982453 D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : w897359 D a)
    (X : Γ) (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩)
    (htop : Top (C.S x') a (algebraMap K F z) X) (i : Fin 3)
    (h : v359527 D ((C.S x).w d) ((C.S x).δ d) (w002935 (algebraMap K F z) i a) X) :
    v359527 D ((C.S x').w d') ((C.S x').δ d') (w002935 (algebraMap K F z) i a) X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hδ, len, -, w399197⟩ := C.edge _ _ he
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w841737 := htop.2.2.2 d'
  have hX : X ≠ 0 := htop.1.1
  have w911548 : w875373 X = 0 := htop.1.2.1
  have w106440 := (C.S x').ap d'
  change (C.S x).δ d = (C.S x').δ d' at hδ
  rw [← hδ] at w841737 w106440 ⊢
  have hR : ∀ g ∈ w982453 D ((C.S x).δ d) a (algebraMap K F z),
      ((C.S x).w d g = 0 ↔ (C.S x').w d' g = 0) ∧ w875373 ((C.S x').w d' g) = -w875373 ((C.S x).w d g) ∧
        w553964 ((C.S x').w d' g) = w553964 ((C.S x).w d g) - len * w875373 ((C.S x).w d g) := by
    intro g hg
    have hm := w399197 g hg
    exact ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], hm.1, hm.2.1⟩
  have w802460 := hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a (algebraMap K F z) hz' ha
    (fun g hg => (w399197 g hg).2.2)
  have w436837 := hC K F D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)
    (w422632 (C.S x) d) ((C.S x).ap d) hz' ha
  have w862800 := hC K F D ((C.S x').w d') ((C.S x).δ d) a (algebraMap K F z)
    (w422632 (C.S x') d') w106440 hz' ha
  obtain ⟨⟨s, hr, hz2, -⟩, hnb⟩ := h
  have hr' : w022940 D ((C.S x').w d') ((C.S x).δ d) (v157470 a (algebraMap K F z) (i, s)) :=
    ((w802460.2 (i, s)).1).1 hr
  obtain ⟨hx1, -⟩ := (w436837 (i, s)).2 hr
  obtain ⟨w132172, w258206, -⟩ := (w862800 (i, s)).2 hr'
  obtain ⟨g, hg, hxg, w218006⟩ := w802460.1 _ (Or.inl rfl)
  have hX2 : w875373 (X ^ 2) = 0 := by rw [(w332646 hX 2).2, w911548]; simp
  have w316762 : (C.S x).w d g = X ^ 2 := by rw [← hxg, hx1]; exact hz2
  have w912815 : (C.S x').w d' g = (C.S x).w d g :=
    w933861 (hR g hg).1 (hR g hg).2.1 (hR g hg).2.2 (by rw [w316762]; exact hX2)
  refine ⟨⟨s, hr', ?_, ?_⟩, ?_⟩
  · change w211410 D _ _ (v157470 a (algebraMap K F z) (i, s)) = X ^ 2
    rw [← w132172, w218006, w912815, w316762]
  · change w359541 D _ _ (v157470 a (algebraMap K F z) (i, s)) ≤ _
    rw [← w258206]
    exact w841737
  · rcases hnb with hnb | hnb
    · left
      have hq := (w802460.2 (i, false)).2.2
      have hs : v157470 a (algebraMap K F z) (i, false) = w002935 (algebraMap K F z) i a := by
        simp [v157470, v992182]
      rw [hs] at hq
      obtain ⟨g1, hg1, e1, w791086⟩ := hq _ (Or.inr (Or.inr (Or.inr rfl)))
      obtain ⟨g2, hg2, e2, w376330⟩ := hq _ (Or.inr (Or.inl rfl))
      have h1 := hR g1 (w965909 hg1)
      have h2 := hR g2 (w965909 hg2)
      rw [w791086, w376330]
      exact w902324 (n := 8) (by norm_num) h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
        (by rw [← e1, ← e2]; exact hnb)
    · right
      have hm : w163276 D ((C.S x).δ d) (w002935 (algebraMap K F z) i a) ∈
          w982453 D ((C.S x).δ d) a (algebraMap K F z) :=
        w011732 (by norm_num) (w147270 D _ a _ i)
      rw [w933861 (hR _ hm).1 (hR _ hm).2.1 (hR _ hm).2.2 (by rw [hnb]; exact w911548)]
      exact hnb

theorem w901360 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    w553964 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  unfold w553964
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem w231222 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    w875373 (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  unfold w875373
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem w417697 : w553964 (1 : Γ) = 0 ∧ w875373 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, w901360, w231222]
  exact ⟨rfl, neg_zero⟩

theorem w594432 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w553964 (x * y) = w553964 x + w553964 y ∧ w875373 (x * y) = w875373 x + w875373 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, w901360, w901360, w901360,
    w231222, w231222, w231222]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd u')).2) = _
  ring

theorem w759102 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w553964 (x / y) = w553964 x - w553964 y ∧ w875373 (x / y) = w875373 x - w875373 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_div, w901360, w901360, w901360,
    w231222, w231222, w231222]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd u)).2 - (ofLex (Multiplicative.toAdd u')).2) = _
  ring

theorem w569336 {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    w553964 (x ^ n) = n * w553964 x ∧ w875373 (x ^ n) = n * w875373 x := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; exact w417697
  | succ n ih =>
    rw [pow_succ, (w594432 (pow_ne_zero _ hx) hx).1,
      (w594432 (pow_ne_zero _ hx) hx).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem w508033 {x y : Γ} (hx : x ≠ 0) (hxy : x ≤ y) : w553964 x ≤ w553964 y := by
  have hy : y ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr hx) hxy).ne'
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [w901360, w901360]
  exact Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hxy))

theorem w837673 {F : Type} [Field F] (v : Valuation F Γ) {ζ : F}
    (hz : ζ ^ 8 = -1) : v ζ = 1 := by
  have w376869 : v ζ ^ 8 = 1 := by rw [← v.map_pow, hz, v.map_neg, v.map_one]
  have h0 : v ζ ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num)] at w376869
    exact zero_ne_one w376869
  have hp := w569336 h0 8
  rw [w376869, w417697.1, w417697.2] at hp
  apply w795366 h0 one_ne_zero
  · rw [w417697.1]
    have := hp.1
    push_cast at this
    linarith
  · rw [w417697.2]
    have := hp.2
    push_cast at this
    omega

theorem w672103 {x y x' y' : Γ} (hx : w553964 x = w553964 x' ∧ (x = 0 ↔ x' = 0))
    (hy : w553964 y = w553964 y' ∧ (y = 0 ↔ y' = 0)) :
    w553964 (max x y) = w553964 (max x' y') ∧ (max x y = 0 ↔ max x' y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, max_eq_right zero_le, max_eq_right zero_le]
    exact hy
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, max_eq_left zero_le, max_eq_left zero_le]
    exact hx
  have w918091 : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have w860464 : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  have hm : max x y ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr h0) (le_max_left x y)).ne'
  have hm' : max x' y' ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr w918091) (le_max_left x' y')).ne'
  refine ⟨?_, iff_of_false hm hm'⟩
  rcases le_total x y with h | h <;> rcases le_total x' y' with h' | h'
  · rw [max_eq_right h, max_eq_right h']
    exact hy.1
  · rw [max_eq_right h, max_eq_left h']
    have := w508033 h0 h
    have := w508033 w860464 h'
    linarith [hx.1, hy.1]
  · rw [max_eq_left h, max_eq_right h']
    have := w508033 h1 h
    have := w508033 w918091 h'
    linarith [hx.1, hy.1]
  · rw [max_eq_left h, max_eq_left h']
    exact hx.1

theorem w922093 {x y x' y' : Γ} (hx : w553964 x = w553964 x' ∧ (x = 0 ↔ x' = 0))
    (hy : w553964 y = w553964 y' ∧ (y = 0 ↔ y' = 0)) :
    w553964 (min x y) = w553964 (min x' y') ∧ (min x y = 0 ↔ min x' y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, min_eq_left zero_le, min_eq_left zero_le]
    exact ⟨rfl, Iff.rfl⟩
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, min_eq_right zero_le, min_eq_right zero_le]
    exact ⟨rfl, Iff.rfl⟩
  have w918091 : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have w860464 : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  have hm : min x y ≠ 0 := by rcases min_choice x y with h | h <;> rw [h] <;> assumption
  have hm' : min x' y' ≠ 0 := by rcases min_choice x' y' with h | h <;> rw [h] <;> assumption
  refine ⟨?_, iff_of_false hm hm'⟩
  rcases le_total x y with h | h <;> rcases le_total x' y' with h' | h'
  · rw [min_eq_left h, min_eq_left h']
    exact hx.1
  · rw [min_eq_left h, min_eq_right h']
    have := w508033 h0 h
    have := w508033 w860464 h'
    linarith [hx.1, hy.1]
  · rw [min_eq_right h, min_eq_left h']
    have := w508033 h1 h
    have := w508033 w918091 h'
    linarith [hx.1, hy.1]
  · rw [min_eq_right h, min_eq_right h']
    exact hy.1

theorem w964979 {x y x' y' : Γ} (hx : w553964 x = w553964 x' ∧ (x = 0 ↔ x' = 0))
    (hy : w553964 y = w553964 y' ∧ (y = 0 ↔ y' = 0)) :
    w553964 (x * y) = w553964 (x' * y') ∧ (x * y = 0 ↔ x' * y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, zero_mul, zero_mul]
    exact ⟨rfl, Iff.rfl⟩
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, mul_zero, mul_zero]
    exact ⟨rfl, Iff.rfl⟩
  have w918091 : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have w860464 : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  refine ⟨?_, iff_of_false (mul_ne_zero h0 h1) (mul_ne_zero w918091 w860464)⟩
  rw [(w594432 h0 h1).1, (w594432 w918091 w860464).1, hx.1, hy.1]

theorem w706050 {x y x' y' : Γ} (hx : w553964 x = w553964 x' ∧ (x = 0 ↔ x' = 0))
    (hy : w553964 y = w553964 y' ∧ (y = 0 ↔ y' = 0)) :
    w553964 (x / y) = w553964 (x' / y') ∧ (x / y = 0 ↔ x' / y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, zero_div, zero_div]
    exact ⟨rfl, Iff.rfl⟩
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, div_zero, div_zero]
    exact ⟨rfl, Iff.rfl⟩
  have w918091 : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have w860464 : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  refine ⟨?_, iff_of_false (div_ne_zero h0 h1) (div_ne_zero w918091 w860464)⟩
  rw [(w759102 h0 h1).1, (w759102 w918091 w860464).1, hx.1, hy.1]

theorem w855828 {x x' : Γ} (hx : w553964 x = w553964 x' ∧ (x = 0 ↔ x' = 0)) (n : ℕ) :
    w553964 (x ^ n) = w553964 (x' ^ n) ∧ (x ^ n = 0 ↔ x' ^ n = 0) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ⟨rfl, Iff.rfl⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact w964979 ih hx

theorem w481544 {ι : Type} (s : Finset ι) (f f' : ι → Γ)
    (h : ∀ i, w553964 (f i) = w553964 (f' i) ∧ (f i = 0 ↔ f' i = 0)) :
    w553964 (s.sup f) = w553964 (s.sup f') ∧ (s.sup f = 0 ↔ s.sup f' = 0) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · exact ⟨rfl, Iff.rfl⟩
  · intro i s _ ih
    rw [Finset.sup_insert, Finset.sup_insert]
    exact w672103 (h i) ih

theorem w667317 {F : Type} [Field F] (v v' : Valuation F Γ)
    (w573381 : ∀ g, w553964 (v g) = w553964 (v' g)) (b : Fin 4 → F) :
    w553964 (v081207 v b) = w553964 (v081207 v' b) ∧ (v081207 v b = 0 ↔ v081207 v' b = 0) := by
  have hg : ∀ g, w553964 (v g) = w553964 (v' g) ∧ (v g = 0 ↔ v' g = 0) :=
    fun g => ⟨w573381 g, by rw [v.zero_iff, v'.zero_iff]⟩
  unfold v081207 n746359
  exact w706050 (w922093 (w672103 (hg _) (hg _))
    (w672103 (hg _) (hg _))) (w481544 _ _ _ fun i => hg (b i))

theorem w360432 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v v' : Valuation F Γ) (w573381 : ∀ g, w553964 (v g) = w553964 (v' g)) (b : Fin 4 → F) :
    w553964 (f670928 D v b) = w553964 (f670928 D v' b) ∧ (f670928 D v b = 0 ↔ f670928 D v' b = 0) := by
  have hg : ∀ g, w553964 (v g) = w553964 (v' g) ∧ (v g = 0 ↔ v' g = 0) :=
    fun g => ⟨w573381 g, by rw [v.zero_iff, v'.zero_iff]⟩
  unfold f670928 n746359
  exact w706050 (w481544 _ _ _ fun q => hg _)
    (w855828 (w481544 _ _ _ fun i => hg (b i)) 2)

theorem w975465 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) : n746359 v b ≠ 0 := by
  unfold n746359
  exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (hb 0)))
    (Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ 0))).ne'

theorem w042539 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) : v081207 v b ≠ 0 := by
  unfold v081207
  refine div_ne_zero ?_ (w975465 v b hb)
  rcases min_choice (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) with h | h <;> rw [h]
  · exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (hb 0))) (le_max_left _ _)).ne'
  · exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (hb 2))) (le_max_left _ _)).ne'

theorem w615122 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (ha : w439130.w376741.w897359 D a) : f670928 D v a ≠ 0 := by
  unfold f670928
  refine div_ne_zero ?_ (pow_ne_zero _ (w975465 v a ha.ne))
  exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (ha.w727026 0 1 (by decide))))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (v132842 D a q.1 q.2))
      (Finset.mem_univ (0, 1)))).ne'

theorem w450689 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a b : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (c : Fin 4 → K) (hc : ∀ i, v (algebraMap K F (c i)) = 1)
    (hb : ∀ i, b i = algebraMap K F (c i) * a (σ i)) : f670928 D v b = f670928 D v a := by
  have w618899 : ∀ i j, v (v132842 D b i j) = v (v132842 D a (σ i) (σ j)) := by
    intro i j
    have h : v132842 D b i j = algebraMap K F (c i) * algebraMap K F (c j) * v132842 D a (σ i) (σ j) := by
      unfold v132842
      rw [hb i, hb j, Derivation.leibniz, Derivation.leibniz, D.map_algebraMap, D.map_algebraMap]
      simp only [smul_eq_mul, mul_zero, add_zero]
      ring
    rw [h, map_mul, map_mul, hc, hc, one_mul, one_mul]
  have hn : n746359 v b = n746359 v a := by
    unfold n746359
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      show v (b i) ≤ _
      rw [hb i, map_mul, hc, one_mul]
      exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ _)
    · apply Finset.sup_le
      intro i _
      show v (a i) ≤ _
      have h1 : v (a i) = v (b (σ.symm i)) := by
        rw [hb, map_mul, hc, one_mul, Equiv.apply_symm_apply]
      rw [h1]
      exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ _)
  unfold f670928
  rw [hn]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    show v (v132842 D b q.1 q.2) ≤ _
    rw [w618899]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (v132842 D a q.1 q.2))
      (Finset.mem_univ (σ q.1, σ q.2))
  · apply Finset.sup_le
    intro q _
    show v (v132842 D a q.1 q.2) ≤ _
    have h1 : v (v132842 D a q.1 q.2) = v (v132842 D b (σ.symm q.1) (σ.symm q.2)) := by
      rw [w618899, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [h1]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (v132842 D b q.1 q.2))
      (Finset.mem_univ (σ.symm q.1, σ.symm q.2))

theorem w806535 {K F : Type} [Field K] [Field F] [Algebra K F]
    (a : Fin 4 → F) (z : K) (i : Fin 3) : ∃ (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → K),
      (∀ j, c j = 1 ∨ c j = z) ∧
        ∀ j, w002935 (algebraMap K F z) i a j = algebraMap K F (c j) * a (σ j) := by
  fin_cases i
  · refine ⟨Equiv.refl _, fun _ => 1, fun _ => Or.inl rfl, fun j => ?_⟩
    simp [w002935]
  · refine ⟨Equiv.swap 1 2, fun _ => 1, fun _ => Or.inl rfl, fun j => ?_⟩
    fin_cases j <;> simp [w002935, Equiv.swap_apply_of_ne_of_ne]
  · refine ⟨Equiv.swap 1 3, ![1, z, 1, z], fun j => ?_, fun j => ?_⟩
    · fin_cases j <;> simp
    · fin_cases j <;> simp [w002935, Equiv.swap_apply_of_ne_of_ne]

theorem w693607 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (i : Fin 3) : f670928 D v (w002935 (algebraMap K F z) i a) = f670928 D v a := by
  have w573381 : v (algebraMap K F z) = 1 :=
    w837673 v (by rw [← map_pow, hz, map_neg, map_one])
  obtain ⟨σ, c, hc, hb⟩ := w806535 a z i
  refine w450689 D v a _ σ c (fun j => ?_) hb
  rcases hc j with h | h <;> rw [h]
  · rw [map_one, map_one]
  · exact w573381

theorem w303079 {K F : Type} [Field K] [Field F] [Algebra K F]
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : ∀ j, a j ≠ 0) (i : Fin 3) :
    ∀ j, w002935 (algebraMap K F z) i a j ≠ 0 := by
  have w333658 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  obtain ⟨σ, c, hc, hb⟩ := w806535 a z i
  intro j
  rw [hb j]
  refine mul_ne_zero ?_ (ha _)
  rcases hc j with h | h <;> rw [h]
  · rw [map_one]
    exact one_ne_zero
  · exact (map_ne_zero (algebraMap K F)).mpr w333658

theorem w981407 {F : Type} [Field F] (L : List F) {g : F} (h : g ∈ w111896 20 L) :
    g ∈ w111896 200 L := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, fun i => (he i).trans (by norm_num), rfl⟩

theorem w715290 {F : Type} [Field F] (v v' : Valuation F Γ) (T : Set F) (len : ℝ)
    (hT : ∀ g ∈ T, w553964 (v' g) = w553964 (v g) - len * w875373 (v g))
    (f : Valuation F Γ → Γ) (hf : ∃ g ∈ T, f v = v g ∧ f v' = v' g) :
    w553964 (f v') = w553964 (f v) - len * w875373 (f v) := by
  obtain ⟨g, hg, h1, h2⟩ := hf
  rw [h1, h2]
  exact hT g hg

theorem w875674 (hE : w156162) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => w982453 D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : w897359 D a)
    (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩) :
    ∃ len : ℝ, 0 < len ∧ ∀ i : Fin 3,
      w553964 (v081207 (C.S x').w579066 (w002935 (algebraMap K F z) i a) * f670928 D (C.S x').w579066 a) =
        w553964 (v081207 (C.S x).w579066 (w002935 (algebraMap K F z) i a) * f670928 D (C.S x).w579066 a) -
          len * w875373 (v081207 ((C.S x).w d) (w002935 (algebraMap K F z) i a) * f670928 D ((C.S x).w d) a) ∧
      w553964 (v688224 D (C.S x').w579066 (w002935 (algebraMap K F z) i a)) =
        w553964 (v688224 D (C.S x).w579066 (w002935 (algebraMap K F z) i a)) -
          len * w875373 (v688224 D ((C.S x).w d) (w002935 (algebraMap K F z) i a)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨-, len, hlen, w107963⟩ := C.edge _ _ he
  have hT : ∀ g ∈ w439130.w376741.w982453 D ((C.S x).δ d) a (algebraMap K F z),
      w875373 ((C.S x').w d' g) = -w875373 ((C.S x).w d g) ∧
        w553964 ((C.S x').w d' g) = w553964 ((C.S x).w d g) - len * w875373 ((C.S x).w d g) ∧
        ((C.S x).w d g ≤ 1 ↔ (C.S x').w d' g ≤ 1) := w107963
  obtain ⟨w400209, w238992⟩ := hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a
    (algebraMap K F z) hz' ha (fun g hg => (hT g hg).2.2)
  have hT' : ∀ g ∈ w439130.w376741.w982453 D ((C.S x).δ d) a (algebraMap K F z),
      w553964 ((C.S x').w d' g) = w553964 ((C.S x).w d g) - len * w875373 ((C.S x).w d g) :=
    fun g hg => (hT g hg).2.1
  have hep := w715290 _ _ _ len hT' (fun v => f670928 D v a)
    (w400209 _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  refine ⟨len, hlen, fun i => ?_⟩
  obtain ⟨-, -, hq⟩ := w238992 (i, false)
  obtain ⟨g, hg, h1, h2⟩ := hq _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have w890153 := w715290 _ _ _ len hT' (fun v => v081207 v (w002935 (algebraMap K F z) i a))
    ⟨g, w981407 _ hg, h1, h2⟩
  have hb := w303079 a z hz ha.ne i
  have hs0 : ∀ v : Valuation F Γ, v081207 v (w002935 (algebraMap K F z) i a) ≠ 0 :=
    fun v => w042539 v _ hb
  have he0 : ∀ v : Valuation F Γ, f670928 D v a ≠ 0 := fun v => w615122 D v a ha
  have w240261 : ∀ (y : C.V) (e : (C.S y).Dir),
      w553964 (v081207 (C.S y).w579066 (w002935 (algebraMap K F z) i a)) =
               w553964 (v081207 ((C.S y).w e) (w002935 (algebraMap K F z) i a)) ∧
        w553964 (f670928 D (C.S y).w579066 a) = w553964 (f670928 D ((C.S y).w e) a) := fun y e =>
    ⟨(w667317 _ _ (fun g => ((C.S y).size e g).symm) _).1,
      (w360432 D _ _ (fun g => ((C.S y).size e g).symm) a).1⟩
  obtain ⟨w456038, w475049⟩ := w240261 x d
  obtain ⟨w303567, w824431⟩ := w240261 x' d'
  unfold v688224
  rw [w693607 D _ a z hz i, w693607 D _ a z hz i,
    w693607 D _ a z hz i]
  rw [(w594432 (hs0 _) (he0 _)).1, (w594432 (hs0 _) (he0 _)).1,
    (w594432 (hs0 _) (he0 _)).2, (w759102 (he0 _) (hs0 _)).1,
    (w759102 (he0 _) (hs0 _)).1, (w759102 (he0 _) (hs0 _)).2]
  push_cast
  constructor
  · rw [mul_add]
    linarith
  · rw [mul_sub]
    linarith

theorem w888494 : w875373 (0 : Γ) = 0 := by
  unfold w875373
  simp

theorem w992882 (x : Γ) : w875373 x⁻¹ = -w875373 x := by
  by_cases hx : x = 0
  · subst hx
    simp [w888494]
  · obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
    rw [← WithZero.coe_inv]
    unfold w875373
    rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
    simp only [WithZero.unzero_coe, toAdd_inv]
    rfl

theorem w758932 (x y : Γ) : w875373 (x * y) = 0 ∨ w875373 (x * y) = w875373 x + w875373 y := by
  by_cases hx : x = 0
  · left
    subst hx
    simp [w888494]
  by_cases hy : y = 0
  · left
    subst hy
    simp [w888494]
  right
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨h, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  unfold w875373
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_mul]
  change -((ofLex (Multiplicative.toAdd g)).2 + (ofLex (Multiplicative.toAdd h)).2) = _
  ring

theorem w402017 (x y : Γ) : w875373 (x / y) = 0 ∨ w875373 (x / y) = w875373 x - w875373 y := by
  rw [div_eq_mul_inv]
  rcases w758932 x y⁻¹ with h | h
  · exact Or.inl h
  · right
    rw [h, w992882]
    ring

theorem w566969 (x y : Γ) : w875373 (max x y) = w875373 x ∨ w875373 (max x y) = w875373 y := by
  rcases max_choice x y with h | h <;> simp [h]

theorem w488253 (x y : Γ) : w875373 (min x y) = w875373 x ∨ w875373 (min x y) = w875373 y := by
  rcases min_choice x y with h | h <;> simp [h]

theorem w887326 {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → Γ)
    (h : ∀ i, w875373 (f i) = 0) : w875373 (Finset.univ.sup f) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  rw [hi]
  exact h i

theorem w584260 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F)
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have w376869 : w ζ ^ 8 = 1 := by rw [← map_pow, h, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · have := pow_lt_one₀ (zero_le : (0 : Γ) ≤ w ζ) h1 (n := 8) (by norm_num)
    rw [w376869] at this
    exact absurd this (lt_irrefl 1)
  · exact h1
  · have := one_lt_pow₀ h1 (n := 8) (by norm_num)
    rw [w376869] at this
    exact absurd this (lt_irrefl 1)

theorem w712358 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (i : Fin 3) :
    ∃ (σ : Fin 4 ≃ Fin 4) (c : Fin 4 → F), (∀ j, w002935 ζ i a j = c j * a (σ j)) ∧
      ∀ j, c j = 1 ∨ c j = ζ := by
  fin_cases i
  · exact ⟨Equiv.refl _, fun _ => 1, fun j => by simp [w002935], fun _ => Or.inl rfl⟩
  · refine ⟨Equiv.swap 1 2, fun _ => 1, fun j => ?_, fun _ => Or.inl rfl⟩
    fin_cases j <;> simp [w002935, Equiv.swap_apply_of_ne_of_ne]
  · refine ⟨Equiv.swap 1 3, ![1, ζ, 1, ζ], fun j => ?_, fun j => ?_⟩
    · fin_cases j <;> simp [w002935, Equiv.swap_apply_of_ne_of_ne]
    · fin_cases j <;> simp

theorem w796721 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a b : Fin 4 → F) (σ : Fin 4 ≃ Fin 4) (c : Fin 4 → F)
    (hb : ∀ j, b j = c j * a (σ j)) (hc : ∀ j, w (c j) = 1 ∧ D (c j) = 0) :
    n746359 w b = n746359 w a ∧ f670928 D w b = f670928 D w a := by
  have hw : ∀ j, w (b j) = w (a (σ j)) := fun j => by rw [hb, map_mul, (hc j).1, one_mul]
  have w618899 : ∀ p q, w (v132842 D b p q) = w (v132842 D a (σ p) (σ q)) := by
    intro p q
    have : v132842 D b p q = c p * c q * v132842 D a (σ p) (σ q) := by
      simp only [v132842, hb, Derivation.leibniz, (hc p).2, (hc q).2, smul_eq_mul]
      ring
    rw [this, map_mul, map_mul, (hc p).1, (hc q).1, one_mul, one_mul]
  have hn : n746359 w b = n746359 w a := by
    unfold n746359
    apply le_antisymm
    · exact Finset.sup_le fun j _ => (hw j).symm ▸
        Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ j))
    · refine Finset.sup_le fun j _ => ?_
      have := Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ (σ.symm j))
      simpa [hw] using this
  refine ⟨hn, ?_⟩
  unfold f670928
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (w618899 q.1 q.2).symm ▸
      Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2))
  · refine Finset.sup_le fun q _ => ?_
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
      (Finset.mem_univ (σ.symm q.1, σ.symm q.2))
    simpa [w618899] using this

theorem w920551 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) : v081207 w b = min (e721402 w b) (e721402 w (w023256 b)) := by
  have hn : n746359 w (w023256 b) = n746359 w b :=
    (w796721 D w b (w023256 b) ((Equiv.swap 0 2).trans (Equiv.swap 1 3)) (fun _ => 1)
      (fun j => by fin_cases j <;> simp [w023256, Equiv.swap_apply_of_ne_of_ne])
      (fun _ => ⟨map_one w, D.map_one_eq_zero⟩)).1
  have hmono : Monotone fun x : Γ => x / n746359 w b := fun x y hxy => by
    simp only [div_eq_mul_inv]
    rw [mul_comm x, mul_comm y]
    exact mul_le_mul_right hxy _
  unfold v081207 e721402
  rw [hn]
  simpa [w023256] using hmono.map_min

theorem w174160 (hF : w825791) (hN : w883844) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (B : Set F) (hz : z ^ 8 = -1) (ha : w897359 D a) (hm : w103961 K a)
    (hb : v929462 D a ⊆ B) (d : S.Dir)
    (hd : S.v810589 B d ∨ ∃ n : ℤ, 0 ≤ n ∧ S.v728938 (w982453 D (S.δ d) a (algebraMap K F z)) n d) (i : Fin 3) :
    0 ≤ w875373 (v081207 (S.w d) (w002935 (algebraMap K F z) i a) * f670928 D (S.w d) a) ∧
      0 ≤ w875373 (v688224 D (S.w d) (w002935 (algebraMap K F z) i a)) := by
  have w321604 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.w d (algebraMap K F z) = 1 := w584260 _ _ w321604
  have w339700 : D (algebraMap K F z) = 0 := D.map_algebraMap z
  obtain ⟨σ, c, w887369, hc⟩ := w712358 (algebraMap K F z) a i
  have hc' : ∀ j, S.w d (c j) = 1 ∧ D (c j) = 0 := fun j => by
    rcases hc j with h | h <;> rw [h]
    · exact ⟨map_one _, D.map_one_eq_zero⟩
    · exact ⟨hζ, w339700⟩
  have w063764 := w796721 D (S.w d) a _ σ c w887369 hc'
  have key : w875373 (v081207 (S.w d) (w002935 (algebraMap K F z) i a)) = 0 ∧ 0 ≤ w875373 (f670928 D (S.w d) a) := by
    rcases hd with w559697 | ⟨n, hn, w890221⟩
    · have h := (hF K F D S a z 1 hz ha d B hb w559697).2.2
      have haj : ∀ j, w875373 (S.w d (a j)) = 0 := fun j => h _ ⟨j, j, Or.inl rfl⟩
      have w316654 : ∀ j, w875373 (S.w d (w002935 (algebraMap K F z) i a j)) = 0 := fun j => by
        rw [w887369 j, map_mul, (hc' j).1, one_mul]
        exact haj _
      have hnA : w875373 (n746359 (S.w d) a) = 0 := w887326 _ haj
      have w728341 : w875373 (n746359 (S.w d) a ^ 2) = 0 := by
        rw [pow_two]
        rcases w758932 (n746359 (S.w d) a) (n746359 (S.w d) a) with h1 | h1 <;> omega
      constructor
      · unfold v081207
        rw [w063764.1]
        have hm : w875373 (min (max (S.w d (w002935 (algebraMap K F z) i a 0))
            (S.w d (w002935 (algebraMap K F z) i a 1))) (max (S.w d (w002935 (algebraMap K F z) i a 2))
            (S.w d (w002935 (algebraMap K F z) i a 3)))) = 0 := by
          rcases w488253 (max (S.w d (w002935 (algebraMap K F z) i a 0))
            (S.w d (w002935 (algebraMap K F z) i a 1))) (max (S.w d (w002935 (algebraMap K F z) i a 2))
            (S.w d (w002935 (algebraMap K F z) i a 3))) with h1 | h1 <;> rw [h1]
          · rcases w566969 (S.w d (w002935 (algebraMap K F z) i a 0))
              (S.w d (w002935 (algebraMap K F z) i a 1)) with h2 | h2 <;> rw [h2] <;> exact w316654 _
          · rcases w566969 (S.w d (w002935 (algebraMap K F z) i a 2))
              (S.w d (w002935 (algebraMap K F z) i a 3)) with h2 | h2 <;> rw [h2] <;> exact w316654 _
        rcases w402017 _ (n746359 (S.w d) a) with h1 | h1 <;> omega
      · unfold f670928
        have hs : w875373 (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (v132842 D a q.1 q.2)) = 0 :=
          w887326 _ fun q => h _ ⟨q.1, q.2, Or.inr (Or.inr (Or.inr rfl))⟩
        rcases w402017
          (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (v132842 D a q.1 q.2))
          (n746359 (S.w d) a ^ 2) with h1 | h1 <;> omega
    · have h := hN K F D S a z 1 hz ha hm d n hn w890221
      have h0 := (h.2.2.2 (i, false)).1
      have h1 := (h.2.2.2 (i, true)).1
      simp only [v157470, v992182] at h0 h1
      refine ⟨?_, h.2.2.1⟩
      rw [w920551 D]
      rcases w488253 (e721402 (S.w d) (w002935 (algebraMap K F z) i a))
        (e721402 (S.w d) (w023256 (w002935 (algebraMap K F z) i a))) with h2 | h2 <;> rw [h2]
      · exact h0
      · exact h1
  obtain ⟨hs, he⟩ := key
  unfold v688224
  rw [w063764.2]
  constructor
  · rcases w758932 (v081207 (S.w d) (w002935 (algebraMap K F z) i a)) (f670928 D (S.w d) a)
      with h | h <;> omega
  · rcases w402017 (f670928 D (S.w d) a) (v081207 (S.w d) (w002935 (algebraMap K F z) i a))
      with h | h <;> omega

theorem w751074 (m : Multiplicative (ℝ ×ₗ ℤ)) :
    w553964 (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 ∧
      w875373 (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
  unfold w553964 w875373
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp

theorem w677487 {γ : Γ} (h : γ ≠ 0) :
    ∃ m : Multiplicative (ℝ ×ₗ ℤ), (m : Γ) = γ :=
  ⟨_, WithZero.coe_unzero h⟩

theorem w925075 {γ γ' : Γ} (h : γ ≠ 0) (hle : γ ≤ γ') : γ' ≠ 0 := by
  rintro rfl
  exact h (le_antisymm hle zero_le)

theorem w967404 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ ≤ γ' ↔ w553964 γ < w553964 γ' ∨ w553964 γ = w553964 γ' ∧ w875373 γ' ≤ w875373 γ := by
  obtain ⟨m, rfl⟩ := w677487 h
  obtain ⟨m', rfl⟩ := w677487 h'
  rw [(w751074 m).1, (w751074 m').1, (w751074 m).2,
    (w751074 m').2, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩

theorem w829279 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hle : γ ≤ γ') :
    w553964 γ ≤ w553964 γ' := by
  rcases (w967404 h h').1 hle with h1 | ⟨h1, -⟩
  · exact h1.le
  · exact h1.le

theorem w901154 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    w553964 (γ * γ') = w553964 γ + w553964 γ' ∧ w875373 (γ * γ') = w875373 γ + w875373 γ' := by
  obtain ⟨m, rfl⟩ := w677487 h
  obtain ⟨m', rfl⟩ := w677487 h'
  rw [← WithZero.coe_mul, (w751074 _).1, (w751074 _).2,
    (w751074 m).1, (w751074 m).2, (w751074 m').1,
    (w751074 m').2]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd m)).2 + (ofLex (Multiplicative.toAdd m')).2) = _
  ring

theorem w893242 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    w553964 (γ / γ') = w553964 γ - w553964 γ' ∧ w875373 (γ / γ') = w875373 γ - w875373 γ' := by
  obtain ⟨m, rfl⟩ := w677487 h
  obtain ⟨m', rfl⟩ := w677487 h'
  rw [← WithZero.coe_div, (w751074 _).1, (w751074 _).2,
    (w751074 m).1, (w751074 m).2, (w751074 m').1,
    (w751074 m').2]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd m)).2 - (ofLex (Multiplicative.toAdd m')).2) = _
  ring

theorem w305386 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w553964 (max x y) = max (w553964 x) (w553964 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (w829279 hx hy h)]
  · rw [max_eq_left h, max_eq_left (w829279 hy hx h)]

theorem w297836 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w553964 (min x y) = min (w553964 x) (w553964 y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (w829279 hx hy h)]
  · rw [min_eq_right h, min_eq_right (w829279 hy hx h)]

theorem w901706 {x x' y y' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ w553964 x = w553964 x')
    (hy : y ≠ 0 ∧ y' ≠ 0 ∧ w553964 y = w553964 y') :
    max x y ≠ 0 ∧ max x' y' ≠ 0 ∧ w553964 (max x y) = w553964 (max x' y') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, w911673⟩ := hy
  refine ⟨w925075 h1 (le_max_left _ _), w925075 h2 (le_max_left _ _), ?_⟩
  rw [w305386 h1 h4, w305386 h2 h5, h3, w911673]

theorem w244548 {x x' y y' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ w553964 x = w553964 x')
    (hy : y ≠ 0 ∧ y' ≠ 0 ∧ w553964 y = w553964 y') :
    min x y ≠ 0 ∧ min x' y' ≠ 0 ∧ w553964 (min x y) = w553964 (min x' y') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, w911673⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · rcases min_choice x y with e | e <;> rw [e] <;> assumption
  · rcases min_choice x' y' with e | e <;> rw [e] <;> assumption
  · rw [w297836 h1 h4, w297836 h2 h5, h3, w911673]

theorem w795805 {x x' y y' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ w553964 x = w553964 x')
    (hy : y ≠ 0 ∧ y' ≠ 0 ∧ w553964 y = w553964 y') :
    x / y ≠ 0 ∧ x' / y' ≠ 0 ∧ w553964 (x / y) = w553964 (x' / y') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, w911673⟩ := hy
  refine ⟨div_ne_zero h1 h4, div_ne_zero h2 h5, ?_⟩
  rw [(w893242 h1 h4).1, (w893242 h2 h5).1, h3, w911673]

theorem w802906 {x x' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ w553964 x = w553964 x') :
    x ^ 2 ≠ 0 ∧ x' ^ 2 ≠ 0 ∧ w553964 (x ^ 2) = w553964 (x' ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨pow_ne_zero _ h1, pow_ne_zero _ h2, ?_⟩
  rw [pow_two, pow_two, (w901154 h1 h1).1, (w901154 h2 h2).1, h3]

theorem w791483 {F ι : Type} [Field F] (s : Finset ι) (u v : Valuation F Γ)
    (f : ι → F) (hs : ∀ g, w553964 (u g) = w553964 (v g)) (q0 : ι) (h0 : q0 ∈ s) (w190203 : f q0 ≠ 0) :
    (s.sup fun q => u (f q)) ≠ 0 ∧ (s.sup fun q => v (f q)) ≠ 0 ∧
      w553964 (s.sup fun q => u (f q)) = w553964 (s.sup fun q => v (f q)) := by
  have w713276 : s.Nonempty := ⟨q0, h0⟩
  obtain ⟨w087246, w094685, e1⟩ := Finset.exists_mem_eq_sup s w713276 fun q => u (f q)
  obtain ⟨w105579, w423175, e2⟩ := Finset.exists_mem_eq_sup s w713276 fun q => v (f q)
  have a1 : v (f w087246) ≤ v (f w105579) := by
    rw [← e2]; exact Finset.le_sup (f := fun q => v (f q)) w094685
  have a2 : u (f w105579) ≤ u (f w087246) := by
    rw [← e1]; exact Finset.le_sup (f := fun q => u (f q)) w423175
  have a3 : u (f q0) ≤ u (f w087246) := by
    rw [← e1]; exact Finset.le_sup (f := fun q => u (f q)) h0
  have w560602 : v (f q0) ≤ v (f w105579) := by
    rw [← e2]; exact Finset.le_sup (f := fun q => v (f q)) h0
  have n1 : u (f w087246) ≠ 0 := w925075 ((u.ne_zero_iff).2 w190203) a3
  have w570428 : v (f w105579) ≠ 0 := w925075 ((v.ne_zero_iff).2 w190203) w560602
  have w353704 : v (f w087246) ≠ 0 := (v.ne_zero_iff).2 ((u.ne_zero_iff).1 n1)
  have w780395 : u (f w105579) ≠ 0 := (u.ne_zero_iff).2 ((v.ne_zero_iff).1 w570428)
  rw [e1, e2]
  refine ⟨n1, w570428, le_antisymm ?_ ?_⟩
  · rw [hs]; exact w829279 w353704 w570428 a1
  · rw [← hs]; exact w829279 w780395 n1 a2

theorem w961084 {F ι : Type} [Field F] (s : Finset ι) (v : Valuation F Γ)
    (f : ι → F) (w573381 : ∀ g, w875373 (v g) = 0) (w713276 : s.Nonempty) :
    w875373 (s.sup fun q => v (f q)) = 0 := by
  obtain ⟨w087246, -, e1⟩ := Finset.exists_mem_eq_sup s w713276 fun q => v (f q)
  rw [e1]
  exact w573381 _

theorem w774154 {x y : Γ} (hx : w875373 x = 0) (hy : w875373 y = 0) :
    w875373 (max x y) = 0 ∧ w875373 (min x y) = 0 := by
  constructor
  · rcases max_choice x y with e | e <;> rw [e] <;> assumption
  · rcases min_choice x y with e | e <;> rw [e] <;> assumption

theorem w283279 {x y : Γ} (hx : x ≠ 0 ∧ w875373 x = 0) (hy : y ≠ 0 ∧ w875373 y = 0) :
    x / y ≠ 0 ∧ w875373 (x / y) = 0 := by
  refine ⟨div_ne_zero hx.1 hy.1, ?_⟩
  rw [(w893242 hx.1 hy.1).2, hx.2, hy.2, sub_zero]

theorem w254401 {x : Γ} (hx : x ≠ 0 ∧ w875373 x = 0) : x ^ 2 ≠ 0 ∧ w875373 (x ^ 2) = 0 := by
  refine ⟨pow_ne_zero _ hx.1, ?_⟩
  rw [pow_two, (w901154 hx.1 hx.1).2, hx.2, add_zero]

theorem w806420 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u v : Valuation F Γ) (b : Fin 4 → F)
    (hs : ∀ g, w553964 (u g) = w553964 (v g)) (hb : ∀ k, b k ≠ 0) (hp : v132842 D b 0 1 ≠ 0) :
    v688224 D u b ≠ 0 ∧ v688224 D v b ≠ 0 ∧ w553964 (v688224 D u b) = w553964 (v688224 D v b) := by
  have base : ∀ k, u (b k) ≠ 0 ∧ v (b k) ≠ 0 ∧ w553964 (u (b k)) = w553964 (v (b k)) :=
    fun k => ⟨(u.ne_zero_iff).2 (hb k), (v.ne_zero_iff).2 (hb k), hs _⟩
  have hA : (Finset.univ.sup fun k : Fin 4 => u (b k)) ≠ 0 ∧
      (Finset.univ.sup fun k : Fin 4 => v (b k)) ≠ 0 ∧
      w553964 (Finset.univ.sup fun k : Fin 4 => u (b k)) =
        w553964 (Finset.univ.sup fun k : Fin 4 => v (b k)) :=
    w791483 Finset.univ u v b hs 0 (Finset.mem_univ _) (hb 0)
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => u (v132842 D b q.1 q.2)) ≠ 0 ∧
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (v132842 D b q.1 q.2)) ≠ 0 ∧
      w553964 (Finset.univ.sup fun q : Fin 4 × Fin 4 => u (v132842 D b q.1 q.2)) =
        w553964 (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (v132842 D b q.1 q.2)) :=
    w791483 Finset.univ u v (fun q : Fin 4 × Fin 4 => v132842 D b q.1 q.2) hs (0, 1)
      (Finset.mem_univ _) hp
  have hM := w244548 (w901706 (base 0) (base 1))
    (w901706 (base 2) (base 3))
  exact w795805 (w795805 hS (w802906 hA))
    (w795805 hM hA)

theorem w886586 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (w573381 : ∀ g, w875373 (v g) = 0)
    (hb : ∀ k, b k ≠ 0) (hp : v132842 D b 0 1 ≠ 0) : w875373 (v688224 D v b) = 0 := by
  have hA : (Finset.univ.sup fun k : Fin 4 => v (b k)) ≠ 0 ∧
      w875373 (Finset.univ.sup fun k : Fin 4 => v (b k)) = 0 :=
    ⟨(w791483 Finset.univ v v b (fun _ => rfl) 0 (Finset.mem_univ _) (hb 0)).1,
      w961084 Finset.univ v b w573381 Finset.univ_nonempty⟩
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (v132842 D b q.1 q.2)) ≠ 0 ∧
      w875373 (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (v132842 D b q.1 q.2)) = 0 :=
    ⟨(w791483 Finset.univ v v (fun q : Fin 4 × Fin 4 => v132842 D b q.1 q.2)
        (fun _ => rfl) (0, 1) (Finset.mem_univ _) hp).1,
      w961084 Finset.univ v (fun q : Fin 4 × Fin 4 => v132842 D b q.1 q.2) w573381
        Finset.univ_nonempty⟩
  have base : ∀ k, v (b k) ≠ 0 ∧ v (b k) ≠ 0 ∧ w553964 (v (b k)) = w553964 (v (b k)) :=
    fun k => ⟨(v.ne_zero_iff).2 (hb k), (v.ne_zero_iff).2 (hb k), rfl⟩
  have hM : min (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) ≠ 0 ∧
      w875373 (min (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3)))) = 0 :=
    ⟨(w244548 (w901706 (base 0) (base 1))
        (w901706 (base 2) (base 3))).1,
      (w774154 (w774154 (w573381 (b 0)) (w573381 (b 1))).1
        (w774154 (w573381 (b 2)) (w573381 (b 3))).1).2⟩
  exact (w283279 (w283279 hS (w254401 hA))
    (w283279 hM hA)).2

theorem w090871 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ha : w897359 D a) :
    w897359 D ![a 0, a 2, a 1, a 3] := by
  obtain ⟨heq, w713276, ⟨w802905, w538570, w179563⟩, w495259⟩ := ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · show a 0 ^ 8 + a 3 ^ 8 = a 2 ^ 8 + a 1 ^ 8
    linear_combination heq
  · intro k
    fin_cases k
    exacts [w713276 0, w713276 2, w713276 1, w713276 3]
  · exact ⟨w538570, w802905, w179563⟩
  · intro r s hrs
    have hσ : Function.Injective (![0, 2, 1, 3] : Fin 4 → Fin 4) := by decide
    have e : v132842 D ![a 0, a 2, a 1, a 3] r s =
        v132842 D a ((![0, 2, 1, 3] : Fin 4 → Fin 4) r) ((![0, 2, 1, 3] : Fin 4 → Fin 4) s) := by
      fin_cases r <;> fin_cases s <;> rfl
    rw [e]
    exact w495259 _ _ (hσ.ne hrs)

theorem w277375 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ha : w897359 D a) (ζ : F) (hζ : ζ ^ 8 = -1)
    (w339700 : D ζ = 0) : w897359 D ![a 0, ζ * a 3, a 2, ζ * a 1] := by
  obtain ⟨heq, w713276, ⟨w802905, w538570, w179563⟩, w495259⟩ := ha
  have w396909 : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · show a 0 ^ 8 + (ζ * a 1) ^ 8 = (ζ * a 3) ^ 8 + a 2 ^ 8
    linear_combination heq + (a 1 ^ 8 - a 3 ^ 8) * hζ
  · intro k
    fin_cases k
    exacts [w713276 0, mul_ne_zero w396909 (w713276 3), w713276 2, mul_ne_zero w396909 (w713276 1)]
  · show a 0 ^ 8 ≠ (ζ * a 3) ^ 8
    intro h
    apply w179563
    linear_combination h + a 3 ^ 8 * hζ
  · exact w538570
  · show a 0 ^ 8 + (ζ * a 1) ^ 8 ≠ 0
    intro h
    apply w802905
    linear_combination h - a 1 ^ 8 * hζ
  · intro r s hrs
    have hσ : Function.Injective (![0, 3, 2, 1] : Fin 4 → Fin 4) := by decide
    have hc : ∀ r, (![1, ζ, 1, ζ] : Fin 4 → F) r ≠ 0 := by
      intro r
      fin_cases r
      exacts [one_ne_zero, w396909, one_ne_zero, w396909]
    have e : v132842 D ![a 0, ζ * a 3, a 2, ζ * a 1] r s =
        (![1, ζ, 1, ζ] : Fin 4 → F) r * (![1, ζ, 1, ζ] : Fin 4 → F) s *
          v132842 D a ((![0, 3, 2, 1] : Fin 4 → Fin 4) r) ((![0, 3, 2, 1] : Fin 4 → Fin 4) s) := by
      fin_cases r <;> fin_cases s <;> simp [v132842, Derivation.leibniz, w339700] <;> ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero (hc r) (hc s)) (w495259 _ _ (hσ.ne hrs))

theorem w754651 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : w897359 D a)
    (i : Fin 3) : w897359 D (w002935 (algebraMap K F z) i a) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  fin_cases i
  · exact ha
  · exact w090871 D a ha
  · exact w277375 D a ha _ hζ (D.map_algebraMap z)

theorem w041182 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : w897359 D a) (i : Fin 3) :
    w897359 D (w002935 (algebraMap K F z) i a) ∧ v688224 D S.w579066 (w002935 (algebraMap K F z) i a) ≠ 0 ∧
      w875373 (v688224 D S.w579066 (w002935 (algebraMap K F z) i a)) = 0 ∧
      ∀ d, 0 ≤ w875373 (v688224 D (S.w d) (w002935 (algebraMap K F z) i a)) →
        v688224 D (S.w d) (w002935 (algebraMap K F z) i a) ≤ v688224 D S.w579066 (w002935 (algebraMap K F z) i a) := by
  have w050337 := w754651 D a z hz ha i
  have hb := w050337.ne
  have hp := w050337.w727026 0 1 (by decide)
  have h0 := w806420 D S.w579066 S.w579066 _ (fun _ => rfl) hb hp
  have w088828 := w886586 D S.w579066 _ S.w342915 hb hp
  refine ⟨w050337, h0.1, w088828, fun d hd => ?_⟩
  obtain ⟨hn1, hn2, hl⟩ := w806420 D (S.w d) S.w579066 _ (S.size d) hb hp
  exact (w967404 hn1 hn2).2 (Or.inr ⟨hl, by rw [w088828]; exact hd⟩)

end w846919

theorem w846919 : w688820 := by
  intro hC hT hF hN w802460 hE hO w594631 w070485 hSp K F _ _ _ _ _ D a z B C hz ha hm hb w359813
  obtain ⟨⟨w790841, w155384⟩, X, ⟨x0, w008460⟩, w264725⟩ := hE K F D a z B C hz ha hm hb w359813
  have hX : X ≠ 0 := w008460.1.1
  have w911548 : w875373 X = 0 := w008460.1.2.1
  have step : ∀ x d x' d', C.Edge ⟨x, d⟩ ⟨x', d'⟩ →
      w486531 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2 → Top (C.S x') a (algebraMap K F z) X :=
    fun x d x' d' he h => w264725 x' (w846919.w069671 hT w802460 K F D a z B C hz ha X hX w911548 x x' d d' he h)
  refine ⟨X, hX, ?_⟩
  rcases w846919.w248532 hC K F D (C.S x0) a z X hz ha w008460 with hout | ⟨i, w181821⟩
  · left
    have w896373 : ∀ x, v426013 D (C.S x).w579066 (C.S x).δ0 a (algebraMap K F z) X ∧ Top (C.S x) a (algebraMap K F z) X := by
      refine w846919.w444643 C _ ?_ x0 ⟨hout, w008460⟩
      rintro x d x' d' he ⟨w224943, htx⟩
      have w088828 := hO K F D (C.S x) a z X hz ha htx w224943 d
      have ht' := step x d x' d' he w088828.2.1
      refine ⟨⟨?_, ht'.2.1, ht'.2.2.1⟩, ht'⟩
      rintro ⟨q, hq⟩
      obtain ⟨s, hs⟩ := ((hT K F D (C.S x') a z X hz ha).2 d').2.2 q.1 ⟨q.2, hq⟩
      exact w088828.1 ⟨(q.1, s), (w846919.w859633 w802460 K F D a z B C hz ha x x' d d' he (q.1, s)).2 hs⟩
    intro x d
    exact hO K F D (C.S x) a z X hz ha (w896373 x).2 (w896373 x).1 d
  · by_cases w491845 : v359527 D (C.S x0).w579066 (C.S x0).δ0 (w002935 (algebraMap K F z) i a) X
    · right
      have w947021 : ∀ x, Flat (C.S x) (w002935 (algebraMap K F z) i a) X := by
        refine w846919.w444643 C _ ?_ x0 (w594631 K F D (C.S x0) a z X hz ha w008460 i w491845)
        intro x d x' d' he hfx
        have hfd := hfx.2.2.2 d
        have ht' := step x d x' d' he (w846919.w873017 hC K F D (C.S x) a z X hz ha i d hfd.1)
        have w630691 := w846919.w499806 hC w802460 K F D a z B C hz ha X x x' d d' he ht' i hfd
        obtain ⟨s, hs, -, -⟩ := w630691.1
        have hz' := w846919.w521617 hC hT hO K F D (C.S x') a z X hz ha ht' i s d' hs
        have w167001 : v359527 D (C.S x').w579066 (C.S x').δ0 (w002935 (algebraMap K F z) i a) X := by
          by_contra hn
          exact (w070485 K F D (C.S x') a z X hz ha ht' i hz' hn).2.1 d' w630691
        exact w594631 K F D (C.S x') a z X hz ha ht' i w167001
      have := C.finite
      have : Nonempty C.V := ⟨x0⟩
      obtain ⟨x1, hx1⟩ := Finite.exists_max fun x => w553964 (v688224 D (C.S x).w579066 (w002935 (algebraMap K F z) i a))
      generalize hL : v688224 D (C.S x1).w579066 (w002935 (algebraMap K F z) i a) = L at hx1
      have hmax : ∀ x, v688224 D (C.S x).w579066 (w002935 (algebraMap K F z) i a) = L → w783729 (C.S x) (w002935 (algebraMap K F z) i a) L := by
        intro x hx
        obtain ⟨w749849, -, -, hle⟩ := w846919.w041182 K F D (C.S x) a z hz ha i
        have hst := hSp K F D (C.S x) (w002935 (algebraMap K F z) i a) z X hz w749849 (w947021 x) (fun d => hle d (by
          rcases C.kinds x d with ⟨⟨x', d'⟩, he⟩ | hk | hk
          · obtain ⟨len, hlen, hI⟩ := w846919.w875674 w802460 K F D a z B C hz ha x x' d d' he
            exact w846919.w577519 hlen (hI i).2 (hx1 x') (by rw [hx])
          · exact (w846919.w174160 hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inl hk) i).2
          · exact (w846919.w174160 hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inr hk) i).2))
        rw [hx] at hst
        exact hst
      have hM : ∀ x, v688224 D (C.S x).w579066 (w002935 (algebraMap K F z) i a) = L := by
        refine w846919.w444643 C _ ?_ x1 hL
        intro x d x' d' he hx
        have hst := hmax x hx
        obtain ⟨-, w713276, w088828, -⟩ := w846919.w041182 K F D (C.S x) a z hz ha i
        obtain ⟨-, hne', w278936, -⟩ := w846919.w041182 K F D (C.S x') a z hz ha i
        obtain ⟨len, -, hI⟩ := w846919.w875674 w802460 K F D a z B C hz ha x x' d d' he
        have h1 := (hI i).2
        have h2 : w875373 (v688224 D ((C.S x).w d) (w002935 (algebraMap K F z) i a)) = 0 := by
          rw [hst.2.1 d, ← hx]; exact w088828
        rw [h2] at h1
        simp only [Int.cast_zero, mul_zero, sub_zero] at h1
        rw [← hx]
        exact w846919.w795366 hne' w713276 h1 (by rw [w278936, w088828])
      exact ⟨i, L, fun x => ⟨w947021 x, hmax x (hM x)⟩⟩
    · exfalso
      obtain ⟨Φ, hΦ⟩ : ∃ Φ : C.V → ℝ, ∀ x,
          Φ x = w553964 (v081207 (C.S x).w579066 (w002935 (algebraMap K F z) i a) * f670928 D (C.S x).w579066 a) := ⟨_, fun _ => rfl⟩
      obtain ⟨Z, w512847⟩ : ∃ Z : C.V → Prop, ∀ x, Z x ↔ (Top (C.S x) a (algebraMap K F z) X ∧
          v238800 D (C.S x).w579066 (C.S x).δ0 (w002935 (algebraMap K F z) i a) X ∧
          ¬ v359527 D (C.S x).w579066 (C.S x).δ0 (w002935 (algebraMap K F z) i a) X) := ⟨_, fun _ => Iff.rfl⟩
      have hnext : ∀ x d x' d', Z x → C.Edge ⟨x, d⟩ ⟨x', d'⟩ →
          w486531 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2 → Z x' := by
        intro x d x' d' hx he hxi
        rw [w512847] at hx
        have ht' := step x d x' d' he hxi
        obtain ⟨s, hs, -, -⟩ := hx.2.1
        obtain ⟨s', hs'⟩ := ((hT K F D (C.S x) a z X hz ha).2 d).2.2 i ⟨s, hs⟩
        have hr' := (w846919.w859633 w802460 K F D a z B C hz ha x x' d d' he (i, s')).1 hs'
        rw [w512847]
        refine ⟨ht', w846919.w521617 hC hT hO K F D (C.S x') a z X hz ha ht' i s' d' hr', ?_⟩
        intro hf
        have hfl := w594631 K F D (C.S x') a z X hz ha ht' i hf
        have w266882 := w846919.w499806 hC w802460 K F D a z B C hz ha X x' x d' d (C.symm _ _ he) hx.1 i
          (hfl.2.2.2 d')
        exact (w070485 K F D (C.S x) a z X hz ha hx.1 i hx.2.1 hx.2.2).2.1 d w266882
      have := C.finite
      obtain ⟨x1, w689089, hx1⟩ := Set.exists_max_image {x | Z x} Φ (Set.toFinite _)
        ⟨x0, (w512847 x0).2 ⟨w008460, w181821, w491845⟩⟩
      have hM : ∀ x, Z x ∧ Φ x = Φ x1 := by
        refine w846919.w444643 C _ ?_ x1 ⟨w689089, rfl⟩
        rintro x d x' d' he ⟨hx, w609280⟩
        have hx' := (w512847 x).1 hx
        have w532567 := w070485 K F D (C.S x) a z X hz ha hx'.1 i hx'.2.1 hx'.2.2
        have hdir : ∀ d, w486531 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2 →
            0 ≤ w875373 (v081207 ((C.S x).w d) (w002935 (algebraMap K F z) i a) * f670928 D ((C.S x).w d) a) := by
          intro d hd
          rcases C.kinds x d with ⟨⟨x'', d''⟩, w681963⟩ | hk | hk
          · have w577773 := hnext x d x'' d'' hx w681963 hd
            obtain ⟨len, hlen, hI⟩ := w846919.w875674 w802460 K F D a z B C hz ha x x'' d d'' w681963
            have h2 := hx1 x'' w577773
            rw [hΦ, hΦ] at h2
            rw [hΦ, hΦ] at w609280
            exact w846919.w577519 hlen (hI i).1 h2 w609280
          · exact (w846919.w174160 hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inl hk) i).1
          · exact (w846919.w174160 hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inr hk) i).1
        obtain ⟨hxi, w504776⟩ := w532567.2.2 hdir d
        refine ⟨hnext x d x' d' hx he hxi, ?_⟩
        obtain ⟨len, -, hI⟩ := w846919.w875674 w802460 K F D a z B C hz ha x x' d d' he
        have h1 := (hI i).1
        rw [w504776] at h1
        simp only [Int.cast_zero, mul_zero, sub_zero] at h1
        rw [hΦ x', h1, ← hΦ x]
        exact w609280
      have hxm := (w512847 w790841).1 (hM w790841).1
      exact (w070485 K F D (C.S w790841) a z X hz ha hxm.1 i hxm.2.1 hxm.2.2).1 w155384

end w439130.w376741

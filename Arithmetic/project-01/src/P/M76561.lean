import P.M55969

namespace w595962.v531393

open w807688 NumberField Module Height w814108 in
theorem w209785 : ∀ (n : ℕ) (K : w870640) [NumberField K] (G : Type) [Monoid G]
    [Fintype G], Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → Fintype.card G ≤ n →
    ∃ S : Finset (v419327 K →* G), S.card ≤ w596692 n ∧ ∀ ρ : v419327 K →* G,
      (∃ Z : Finset w340002, ∀ s : v419327 K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) →
      (∀ (w : w793557 K) (E : v200799 w) (s : v419327 K), n < E.p → w963085 E.e 1 s.1 → ρ s = 1) → ρ ∈ S := by
  classical
  unfold w596692
  intro n K _ G _ _ hK hG
  obtain ⟨Z, c, m⟩ := w881394 (w227343 ((w168538 n * w168538 n) ^ w168538 n *
    2 ^ w168538 n * w168538 n ^ w168538 n) (w168538 n + 1))
  rw [← w166684] at c
  let ι : w340002 →+* ℂ := (IsAlgClosed.lift : w340002 →ₐ[ℚ] ℂ)
  let P (x : ℂ × (Z → G)) (ρ : v419327 K →* G) : Prop :=
    ∃ a, ι a = x.1 ∧ ∀ s : v419327 K, ∃ z : Z, ι (s.1 a) = z ∧ ρ s = x.2 z
  refine ⟨(Z ×ˢ Finset.univ).image fun x => if h : ∃ ρ, P x ρ then h.choose else 1,
    Finset.card_image_le.trans ?_, fun ρ h u => ?_⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
    exact Nat.mul_le_mul c ((Nat.pow_le_pow_left hG _).trans (Nat.pow_le_pow_right (finrank_pos.trans_le hK.1) c))
  obtain ⟨L, _, a, d, l, k⟩ := w816293 hK hG h u
  have mem (s : v419327 K) : ι (s.1 a) ∈ Z := by
    obtain ⟨q, p, o, r⟩ := w474886 (ι.comp (s.1.toRingHom.comp (algebraMap L w340002))) d l
    exact m _ q p o r
  have p : P (ι a, fun z => if h : ∃ s : v419327 K, ι (s.1 a) = z then ρ h.choose else 1) ρ :=
    ⟨a, rfl, fun s => ⟨⟨_, mem s⟩, rfl, by
      have h : ∃ t : v419327 K, ι (t.1 a) = ι (s.1 a) := ⟨s, rfl⟩
      dsimp only
      rw [dite_eq_left h]
      exact k _ _ (ι.injective h.choose_spec).symm⟩⟩
  refine Finset.mem_image.2 ⟨_, Finset.mem_product.2 ⟨mem 1, Finset.mem_univ _⟩,
    (dite_eq_left ⟨ρ, p⟩).trans (MonoidHom.ext fun s => ?_)⟩
  obtain ⟨b, hb, q⟩ := (⟨ρ, p⟩ : ∃ ρ, P _ ρ).choose_spec
  obtain ⟨b', hb', q'⟩ := p
  obtain ⟨z, z₁, z₂⟩ := q s
  obtain ⟨z', z₃, w094868⟩ := q' s
  rw [z₂, w094868, Subtype.ext (z₁.symm.trans ((ι.injective (hb.trans hb'.symm) ▸ rfl : ι (s.1 b) = ι (s.1 b')).trans z₃))]

open Matrix

variable {β n S : ℕ}

theorem w179268.w574092 (s : w179268 β n S) (k : ℕ) :
    ∃ R : ∀ g, Finset (Matrix (v589840 g) (v589840 g) ℝ × Matrix (v589840 g) (v589840 g) ℤ),
      (∀ g, (R g).card ≤ w254775 β S k) ∧ w418149 β n fun {_ _ _ g} F =>
        ∀ E, w223412 F.complex E k.factorial → ∃ x ∈ R g, ∃ a, IsUnit a ∧ v551114 F.complex x.1 a ∧
          aᵀ * x.2 * a = E := by
  classical
  obtain ⟨low, q⟩ := And.intro (s.w350224 k) w072379
  obtain ⟨M, e, M₀, w376869, level⟩ : ∃ M : ℕ → ℕ, (∀ g, 8 * w586307 g = M g) ∧ (∀ g, M g ≠ 0) ∧ (∀ g, 8 ∣ M g) ∧
      ∀ g, w586307 g ∣ M g :=
    ⟨_, fun _ => rfl, fun g => by unfold w586307; positivity, fun _ => dvd_mul_right _ _,
      fun _ => dvd_mul_left _ _⟩
  obtain ⟨Y, y⟩ : ∃ Y : ℕ → ℕ, ∀ g,
    w422190 (β + M g + k.factorial) + w254969 β S k + (g + g + 1 + M g) = Y g := ⟨_, fun _ => rfl⟩
  have sum : ∀ g ≤ β, w015496 g (M g) (3 ^ (w710886 (Y g) + Y g)) * 2 ^ k.factorial ^ (g + g) ≤
      w254775 β S k := fun g o => by
    simp only [w254775, e, y]
    exact Finset.single_le_sum (f := fun g => w015496 g (M g) (3 ^ (w710886 (Y g) + Y g)) *
      2 ^ k.factorial ^ (g + g)) (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  generalize w254775 β S k = B, w254969 β S k = G, w710886 = Q at low q y sum ⊢
  clear s
  have k₀ := k.factorial_ne_zero
  have := NeZero.mk k₀
  choose R c m using fun g =>
    w016619 (M₀ g) (w376869 g) (level g) (3 ^ (Q (Y g) + Y g))
  choose S' c' m' using fun g => w982893 (R g ×ˢ Finset.univ)
    fun x y t => w834473.v633342 (g := g) (x := x) (y := y) (t := t) k₀
  refine ⟨fun g => if g ≤ β then S' g else ∅, fun g => ?_, fun K _ A σ g F hb hg hK good E hE => ?_⟩
  · beta_reduce
    split_ifs with hg
    · refine (c' g).trans (le_trans ?_ (sum g hg))
      rw [Finset.card_product]
      exact Nat.mul_le_mul (c g) (by simp)
    · exact Nat.zero_le _
  obtain rfl := F.dim_eq
  obtain ⟨Ω, N, X, s, d, w443008, f⟩ := w756920 F.w154870 hE.alternating hE.positive
  obtain ⟨E', w745764⟩ := hE.exponent
  have i : E' * (Xᵀ * -J _ ℤ) * X = k.factorial • 1 := by rw [Matrix.mul_assoc, f, w745764]
  have cast (m : v589840 _ → ℤ) :
      (F.period *ᵥ fun i => (m i : ℂ)) = N *ᵥ w382696 Ω *ᵥ fun i => ((X *ᵥ m) i : ℂ) := by
    rw [← w443008, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  have cover : w041200 F.exp.ker Ω k.factorial := by
    refine ⟨s, N, d, fun v q => ((F.kernel _).1 q).elim fun m q => ⟨X *ᵥ m, Eq.symm
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) (q.trans (cast m)))⟩, ?_⟩
    rintro _ ⟨v, rfl⟩
    refine (F.kernel _).2 ⟨(E' * (Xᵀ * -J _ ℤ)) *ᵥ v, ?_⟩
    rw [cast, mulVec_mulVec v, w083166 k₀ i, smul_mulVec, one_mulVec, ← mulVec_smul]
    exact congrArg _ (map_nsmul ((w382696 Ω).mulVecLin.toAddMonoidHom.comp
      ((Int.castAddHom ℂ).compLeft _)) _ v).symm
  have small := low K A _ _ _ _ hb hg hK good F.w930496 Ω cover
  obtain ⟨L, _, z, rfl, deg⟩ := cover.w693740 k₀ (M₀ (w807688.dim A)) (w376869 _) hb hg good F.w930496
  replace deg := y _ ▸ le_add_right (le_add_right deg)
  obtain ⟨Ω, mem, T, U, t, u⟩ := m _ L z ((le_add_left deg).trans (Nat.lt_pow_self (by decide)).le)
    (w741426 ((q _ _ 1 _ _ L z _ (y _ ▸ le_add_left le_rfl) one_ne_zero (M₀ _) deg z.w499241
      (small.mono (y _ ▸ le_add_right le_add_self)) (w480844 _)).trans (Nat.cast_le.2 le_self_add)))
  simp only [hg, ite_true]
  exact m' _ (F.complex, E) _ (Finset.mem_product.2 ⟨mem, Finset.mem_univ _⟩)
    (w682058 d (w443008 ▸ F.w154870) f i t u)

open w807688
open private v513519 w515153 w683817.w756377 v551114.mul v551114.v308409 w280816
  w002014 from P.M27204

theorem w179268.v776834 (s : w179268 β n S) : ∀ g ≤ β, w574526 g (min β n) n (v487260 β n S) := by
  classical
  unfold v487260
  intro g hg K _ A hd hD hA good
  obtain ⟨w675720, hd⟩ := le_min_iff.1 hd
  obtain ⟨⟨χ, hχ⟩, f⟩ := w700985 K
  let e : w340002 →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := w340002) (M := ℂ)).toRingHom
  have F : ∀ i, w683817 (A i) e g := fun i => hA i ▸ (f (A i) e).1.some
  obtain ⟨R, hS, p⟩ := s.w574092 (w657636 β S)
  have hn : n + 3 ≤ 3 ^ (2 * β * (2 * β)) + n + 3 := Nat.add_le_add_right (Nat.le_add_left _ _) _
  obtain ⟨U, hU, t⟩ := w209785 (3 ^ (2 * β * (2 * β)) + n + 3) K (Matrix (v589840 g) (v589840 g) (ZMod (3 : ℕ+)))
    ⟨hd.trans (le_of_add_le_left hn), hD.trans (le_of_add_le_left hn)⟩ (by
      have : Fintype.card (Matrix (v589840 g) (v589840 g) (ZMod (3 : ℕ+))) = 3 ^ ((g + g) * (g + g)) := by
        rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_zmod]
        simp
      rw [this, add_assoc]
      exact (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (by omega) (by omega))).trans (Nat.le_add_right _ _))
  choose E hE hinv using fun i => s.w692453 K (A i) e g (F i) w675720 hg ⟨hd, hD⟩ (good i) χ hχ
  choose x hx a ha w745081 w028350 using fun i => p K (A i) e g (F i) w675720 hg ⟨hd, hD⟩ (good i) (E i) (hE i)
  choose b hb using fun i => (ha i).exists_right_inv
  have hmem : ∀ i, v513519 (F i).law 3 (hb i) ∈ U := fun i => t _
    (((f (A i) e).2 g (F i) 3).imp fun Z w512847 s hs => w515153 (hb i) (w512847 s hs))
    fun w E s hp hs => w515153 (hb i) (w683817.w756377 (F i) E
      (good i w E ((le_of_add_le_left hn).trans_lt hp)) (N := 3) ((le_of_add_le_right hn).trans_lt hp) hs)
  obtain ⟨i, -, i', -, w713276, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ) (t := R g ×ˢ U)
    (f := fun i => (x i, v513519 (F i).law 3 (hb i)))
    (by rw [Finset.card_product, Finset.card_fin]; exact Nat.lt_succ_of_le (Nat.mul_le_mul (hS g) hU))
    fun i _ => Finset.mem_coe.2 (Finset.mem_product.2 ⟨hx i, hmem i⟩)
  obtain ⟨hxx, w654578⟩ := Prod.mk.inj heq
  have lin : v551114 (F i).complex (F i').complex (b i' * a i) :=
    v551114.mul (v551114.v308409 (w745081 i') (hb i')) (hxx ▸ w745081 i)
  have inv : b i * a i' * (b i' * a i) = 1 := by
    rw [mul_assoc, ← mul_assoc (a i'), hb i', one_mul, mul_eq_one_comm.1 (hb i)]
  have keep : (b i' * a i)ᵀ * E i' * (b i' * a i) = E i := by
    calc _ = (a i)ᵀ * ((a i' * b i')ᵀ * (x i').2 * (a i' * b i')) * a i := by
          simp only [← w028350 i', transpose_mul, mul_assoc]
      _ = E i := by rw [hb i', transpose_one, one_mul, mul_one, ← hxx, w028350 i]
  obtain ⟨conj, iso⟩ := w842965 K (A i) (A i') e g (F i) (F i') _ lin
  obtain ⟨u, φ, hφ, -⟩ := iso (IsUnit.of_mul_eq_one_right _ inv) fun s => by
    obtain ⟨f', w952638, cf'⟩ := conj s
    rwa [w280816 (hE i) (Nat.factorial_ne_zero _) inv lin w952638 keep ((Group.isUnit s).map (F i).law)
      (hinv i s) (hinv i' s) cf' (N := 3) le_rfl (w002014 (hb i) (hb i') w654578 s)] at cf'
  exact ⟨i, i', w713276, u, φ, hφ⟩

end w595962.v531393

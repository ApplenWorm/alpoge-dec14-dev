import P.M74154

section

open scoped NNReal
namespace w439130.w906888
open w357961 w357961.w075803 w357961.w560388 w357961.w560388.w480668
open w439130.E.w790156 (v066965 w682037 w556548)
open w357961.w075803.w700974 (w757148)

theorem w748493 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ}
    {η : ℝ} {Λ : Finset ℝ} {𝒥 : w080701.w090445 W n η Λ} (h : w588280 𝒥) (hη : 0 ≤ η)
    (ne : Λ.Nonempty) (sub : ∀ l ∈ Λ, w080701.w247121 η l ⊆ w560388.v383305 p)
    (card : Λ.card * w080701.v489123 η ≤ 2) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, w080701.v579514 η l ≤ lam) :
    ∃ (ζ' : w745122 W n) (ξ : w672285 W n),
      w703644 η Λ lam ζ' (w158275 𝒥) ∧ w565755 ζ' ξ (w262536 η Λ) lam := by
  obtain ⟨ζ', ξ, w870895, cont, w305471⟩ := h ne sub lam hl
  refine ⟨ζ', ξ, ⟨w870895, cont.exact, fun E a hE =>
    le_of_sq_le_sq ((w305471 E a hE).trans ?_) (by positivity)⟩, cont⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

private theorem w565755.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ}
    {κ : ℝ} {lam : ℝ≥0} {ζ ζ' : w745122 W n} {ξ w005195 : w672285 W n} (h : w565755 ζ ξ κ lam)
    (hζ : @ζ' = @ζ) (hξ : @w005195 = @ξ) : w565755 ζ' w005195 κ lam := by
  subst hζ hξ
  exact h

theorem w120661 {A : v746865} {d : v622112 A} {n : ℕ} {J t : ℝ} {b C : ℕ} {θ : ℝ}
    (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hb : 3 ≤ b) (ht : 3 ≤ t) (small : 3 * v066965 t < 1 - θ)
    (range : t ^ b ≤ J) (w513829 : 2 ≤ J)
    (w515110 : w439130.w181769.w370106 d (fun p _ _ _ 𝒥 => w588280 (p := p) 𝒥) n 10 2 b C J t) :
    ∃ (ζ ζ' : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n)
      (ξ : ∀ P : Nat.Primes, w672285 (p := P) (A.res P) n),
      w556548 d b C J t (w757148 θ (v066965 t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        w703644 (v066965 t) (w757148 θ (v066965 t) (t ^ b)) (w682037 b t) (ζ' P) (ζ P) ∧
        w565755 (ζ' P) (ξ P) (w262536 (v066965 t) (w757148 θ (v066965 t) (t ^ b))) (w682037 b t) := by
  set Λ := w757148 θ (v066965 t) (t ^ b)
  obtain ⟨hη, w018422⟩ := w439130.E.w790156.w684300 ht
  have hL : 0 < t ^ b := by positivity
  have hmem := w700974.w193655 h0 h1 hη w018422 hL
  have hpos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hL).trans_le (hmem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := w515110 Λ
    (fun l hl => ⟨(hmem l hl).1,
      le_trans (le_mul_of_one_le_right (hpos l hl).le (by linarith)) (hmem l hl).2⟩)
    (w700974.w238431 h0 hη w018422 hL)
  have w800715 : 27 ≤ t ^ b :=
    le_trans (by norm_num)
      ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
  have w539582 : 2 * t ^ b ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  let w032032 (P : Nat.Primes) : Prop := J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10
  choose ζ' ξ w891988 hcont using fun (P : Nat.Primes) (h : w032032 P) =>
    w748493 (hKN P h.1 h.2).2 hη.le (w633269 h0 h1 hη w018422 hL small)
      (w960362 h0 h1 hη w018422 w800715 (w539582.trans h.1)) (w245209 h0 h1 hη w018422)
      (lam := w682037 b t) fun l hl => (hmem l hl).2.trans w439130.E.w790156.w894491
  refine ⟨fun P => if h : w032032 P then w158275 (𝒥 P h.1 h.2) else fun _ _ => 0,
    fun P => if h : w032032 P then ζ' P h else fun _ _ => 0,
    fun P => if h : w032032 P then ξ P h else fun _ _ _ => 0,
    ⟨ht, fun l hl => ⟨hpos l hl, (hmem l hl).2⟩,
      (w700974.w637915 h0 h1 hη w018422).trans_eq ?_, 𝒥,
      fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ⟨?_, ?_⟩⟩
  · rw [v066965, inv_pow, div_inv_eq_mul]
  · funext σ _
    exact dite_eq_left ⟨h, h'⟩
  · refine (w891988 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  · refine (hcont P ⟨h, h'⟩).congr ?_ ?_
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · funext A σ _ _
      exact dite_eq_left ⟨h, h'⟩

end w439130.w906888

end

section

open scoped NNReal
namespace w439130.w906888
open w357961 w357961.w075803 w439130.E
open w439130.E.w790156 (v066965 w682037)

private theorem w517901 {A : v746865} {d : v622112 A} {n : ℕ} (W : w790156.w178017 d n) :
    (20 : ℝ) ≤ W.t := by
  linarith [W.w886819.w115822.2.1, Nat.cast_nonneg (α := ℝ) n]

private theorem w779846 {A : v746865} {d : v622112 A} {n : ℕ} (W : w790156.w178017 d n) {i : ℕ}
    (hi : i ≤ 500) : W.t ^ i ≤ W.J := by
  have hb := W.w886819.w233750
  exact (pow_le_pow_right₀ (by linarith [w517901 W]) (by omega)).trans W.w886819.w006057

private theorem w804091 {n : ℕ} {t J : ℝ} (ht : 0 < t) (w513829 : 0 < J)
    (htJ : t ^ 3 ≤ J) {𝔖 : Finset ℝ} (hc : 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3)
    (B : ℝ → Fin n → Finset Nat.Primes)
    (hB : ∀ z ∈ 𝔖, ∀ j, ((B z j).card : ℝ) ≤ 2 * t⁻¹ ^ 3 * w700974.w473136 J + 2 * J ^ 4) :
    ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤
      (w700974.w473136 J : ℝ) / 50 + J ^ 5 := by
  set bound : ℝ := 2 * t⁻¹ ^ 3 * w700974.w473136 J + 2 * J ^ 4 with hbound
  have hsum : (𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card ≤
      ∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
  have w980654 : ((∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card : ℕ) : ℝ) ≤ 𝔖.card * n * bound := by
    push_cast
    calc ∑ z ∈ 𝔖, ∑ j : Fin n, ((B z j).card : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, bound :=
          Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => hB z hz j
      _ = 𝔖.card * n * bound := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have w132991 : t ^ 3 * t⁻¹ ^ 3 = 1 := by field_simp
  have hinv : (n : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ 1 / 100 := by
    calc (n : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ (t ^ 3 / 100) * t⁻¹ ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (t ^ 3 * t⁻¹ ^ 3) / 100 := by ring
      _ = 1 / 100 := by rw [w132991]
  have hprimes := mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg (α := ℝ) (w700974.w473136 J))
  have w984489 : (n : ℝ) * 𝔖.card * (2 * J ^ 4) ≤ J / 100 * (2 * J ^ 4) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have w697661 : 0 ≤ J ^ 5 := by positivity
  calc ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤ 𝔖.card * n * bound :=
        le_trans (by exact_mod_cast hsum) w980654
    _ = 2 * ((n : ℝ) * 𝔖.card * t⁻¹ ^ 3 * w700974.w473136 J) + (n : ℝ) * 𝔖.card * (2 * J ^ 4) := by
        rw [hbound]; ring
    _ ≤ (w700974.w473136 J : ℝ) / 50 + J ^ 5 := by linarith

private theorem w895142 {A : v746865} {d : v622112 A} {n : ℕ} (W : w790156.w178017 d n) :
    0 ≤ W.w513643 ∧ W.w513643 ≤ ((w682037 W.b W.t : ℕ) : ℝ) ^ 2 * W.J / W.t ^ 17 := by
  have hB := W.w886819
  have hb := hB.w233750
  have w579674 := w517901 W
  have w846707 : 0 ≤ W.t := by linarith
  have w038255 : 1 ≤ W.t := by linarith
  have hc₀ : 0 ≤ W.c₀ := W.hA.nonneg
  have w073567 : W.w513643 = 2 * W.t ^ 2 *
      (W.t ^ W.b * W.t ^ W.C + 2 * W.c₀ * (W.t ^ W.b * W.t ^ W.b * W.t ^ 10)) := by
    unfold w790156.w178017.w513643
    ring
  rw [w073567]
  refine ⟨by positivity, ?_⟩
  have w372015 : 4 * W.t ^ 19 ≤ W.t ^ W.b := by
    calc 4 * W.t ^ 19 ≤ W.t * W.t ^ 19 := by nlinarith [pow_nonneg w846707 19]
      _ = W.t ^ 20 := by ring
      _ ≤ W.t ^ W.b := pow_le_pow_right₀ w038255 (by omega)
  have w247000 : 8 * W.t ^ 31 ≤ W.J := by
    calc 8 * W.t ^ 31 ≤ W.t * W.t ^ 31 := by nlinarith [pow_nonneg w846707 31]
      _ = W.t ^ 32 := by ring
      _ ≤ W.J := w779846 W (by norm_num)
  exact w790156.w178017.w225212 W.t (W.t ^ W.b) (W.t ^ W.C) W.J W.c₀ _ w038255 w372015
    (pow_nonneg w846707 _) hB.w524004 w247000 hc₀ hB.w115822.2.2 w790156.w894491

theorem w584533 (w685318 : w158987) (w467514 : w790156.w950883) (w155199 : w790156.w785344)
    (w512847 : w790156.w669118) (hK : w790156.w392624)
    {A : v746865} {d : v622112 A} {n : ℕ} (W : w790156.w178017 d n) (𝔖 : Finset ℝ)
    (h𝔖 : ∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) (hc : 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3) :
    ∃ S : w143928 d n, v037641 S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ' ∧
      S.W ⊆ w716541 W.J ∧ S.κ' = w560388.w262536 (v066965 W.t) W.Λ ∧ S.lam = (w682037 W.b W.t : ℝ≥0) := by
  have hB := W.w886819
  have hb := hB.w233750
  have w579674 := w517901 W
  have w846707 : 0 ≤ W.t := by linarith
  have w217079 : 0 < W.t := by linarith
  have w281186 : 0 < W.J := by linarith [hB.w144903]
  have hJ1 : 1 ≤ W.J := by linarith [hB.w144903]
  have w644466 : (361 : ℝ) ^ 2 ≤ W.J := by
    have h4 : (20 : ℝ) ^ 4 ≤ W.t ^ 4 := pow_le_pow_left₀ (by norm_num) w579674 4
    have := w779846 W (i := 4) (by norm_num)
    norm_num at h4 ⊢
    linarith
  have w989873 : W.t ^ 2 ≤ 2 * W.J := by linarith [w779846 W (i := 2) (by norm_num)]
  have w448107 : W.t ^ 3 ≤ W.J := w779846 W (by norm_num)
  have hlift : ∀ (z : ℝ) (j : Fin n), ∃ (y : A.M.F) (B : Finset Nat.Primes),
      W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J →
      A.w152852 y ∧ w904492.w327685 y W.w690414 ∧
        d.D y ≤ (1 + W.w676101) * ((j : ℕ) + 1) * w790156.w927159 W.t W.Λ * z + W.w513643 ∧
        (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * w700974.w473136 W.J + 2 * W.J ^ 4 ∧
        ∀ P ∈ w716541 W.J, P ∉ B → ∃ E,
          w395727 ((P : ℕ) ^ n) (fun _ : Unit => w080701.v339805 z 0) E (W.J⁻¹ ^ 4) ∧
            dist (A.w420401 P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.w302694 := by
    intro z j
    by_cases hz : W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J
    · obtain ⟨y, B, h⟩ := w467514 W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := w467514 W j (W.t ^ 2) le_rfl w989873
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B w310462 using hlift
  set w757149 : Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin n => B z j
  have w373821 : (w757149.card : ℝ) ≤ (w700974.w473136 W.J : ℝ) / 50 + W.J ^ 5 :=
    w804091 w217079 w281186 w448107 hc B fun z hz j => by
      obtain ⟨-, -, -, hcard, -⟩ := w310462 z j (h𝔖 z hz)
      exact hcard
  obtain ⟨hcard, w054873⟩ := w685318 W.J w644466 w757149 w373821
  have hsub : w716541 W.J \ w757149 ⊆ w716541 W.J := Finset.sdiff_subset
  have hKW := hK W
  refine ⟨{
    c₀ := W.c₀
    hA := W.hA
    W := w716541 W.J \ w757149
    pmin := ⌈W.J ^ 10⌉₊
    w794754 := 11 * W.t
    hP := fun P hP => by
      obtain ⟨-, -, hceil, w463900⟩ := w054873 P (hsub hP)
      exact ⟨hceil, w463900.trans (by linarith [hB.w115411])⟩
    lam := (w682037 W.b W.t : ℝ≥0)
    κ := w790156.w927159 W.t W.Λ
    κ₁ := w790156.w394330 W.t W.Λ
    κ' := w560388.w262536 (v066965 W.t) W.Λ
    w963999 := le_trans (by positivity) hKW.1
    w417174 := W.w721885
    ζ := W.ζ
    ζ' := W.ζ'
    w870895 := fun P hP => (w512847 W P (hsub hP)).1
    unit := fun P hP => by
      obtain ⟨-, -, -, hunit⟩ := w512847 W P (hsub hP)
      exact hunit
    exact := fun P hP => (w512847 W P (hsub hP)).2.1
    w305471 := fun P hP => by
      obtain ⟨-, -, w752278, -⟩ := w512847 W P (hsub hP)
      exact w752278
    w553183 := W.w832852
    w246440 := fun P hP => (w155199 W).1 P (hsub hP)
    sizes := 𝔖
    w261875 := fun z hz => le_trans (pow_nonneg w846707 2) (h𝔖 z hz).1
    w397178 := W.w690414
    hL := W.w676101
    w967804 := W.w513643
    eL := W.w302694
    w004169 := W.J⁻¹ ^ 4
    lift := y
    w260177 := by
      intro z hz j
      obtain ⟨hfin, w833458, w795580, -, w752278⟩ := w310462 z j (h𝔖 z hz)
      refine ⟨hfin, w833458, w795580,
        fun P hP => w752278 P (hsub hP) fun w982678 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, w982678⟩⟩
    w392597 := ⌊W.J ^ (1 / 4 : ℝ)⌋₊
    w806956 := W.J ^ 3
    η := W.J⁻¹ ^ 2
    one_le := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    w890138 := pow_pos (inv_pos.2 w281186) 2 }, ?_, rfl, rfl, rfl, rfl, hsub, rfl, rfl⟩
  refine
    { card := hcard
      w247121 := fun P hP => by
        obtain ⟨hlo, hhi, -, -⟩ := w054873 P (hsub hP)
        exact ⟨hlo, hhi⟩
      pmin := Nat.le_ceil _
      w794754 := rfl
      c₀ := hB.w115822.2.2
      lam := NNReal.coe_natCast _
      w927159 := ?_
      w417174 := ?_
      w553183 := ?_
      w397178 := Nat.floor_le (pow_nonneg w846707 _)
      hL := rfl
      w967804 := ?_
      eL := ?_
      w004169 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      w392597 := rfl
      w806956 := rfl
      η := rfl }
  all_goals simp only [NNReal.coe_natCast]
  · exact hKW
  · unfold w790156.w178017.w721885 v066965
    refine ⟨by positivity, le_of_eq ?_⟩
    ring
  · exact (w155199 W).2
  · exact w895142 W
  · unfold w790156.w178017.w302694
    have w957859 : 5 ≤ W.b := by omega
    refine w790156.w178017.w819754 W.t _ (W.b - 5) w579674 (by omega) ?_
    rw [← pow_add, Nat.sub_add_cancel w957859]
    exact w790156.w894491

end w439130.w906888

end

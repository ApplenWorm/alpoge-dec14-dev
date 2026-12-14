import P.M33792
import P.M62001

open w403962.v724242 w403962.v050459 w403962.w732699
namespace w595962.w325710

variable {s n g k q R H B ν : ℕ} {f : Fin (s + 1) → ℤ} {φ : w507421 f →+* w687479} {K : w158202}
    [NumberField K]
  {β : Module.Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ} {δ : Fin n → ℚ} {κ : Fin n →
    w507421 f}
  {ζ : w507421 f}

theorem w762092 [DecidableEq w687479] {N M t : ℕ} (hL : w493923 g ≤ M) (h₄ : 4 ∣ M)
    (hN : N ∣ M) (ht : M ≤ t)
    {ξ : w687479} {w : v892385 (Fin g) t → v892385 (Fin g) N → w687479} :
      (w696800 ξ (M := M) w → ∃ y : v892385 (Fin g) M → w687479,
      (∀ r, ∃ l b, y r = w l b) ∧ w313030 ξ y ∧ ∀ l b,
        w l b = v493246 ξ y (w881019 l) ((M / N) • w881019 b)) ∧
        ∀ y : v892385 (Fin g) M → w687479, w313030 ξ y →
          (∀ l b, w l b = v493246 ξ y (w881019 l) ((M / N) • w881019 b)) →
          w696800 ξ (M := M) w := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold w493923; positivity) hL).ne'
  have := NeZero.mk hM
  have := NeZero.mk (ne_zero_of_dvd_ne_zero hM hN)
  refine ⟨fun ⟨e, Ω, c, he, w976298, c₀, h⟩ => ?_, fun y h hw => ?_⟩
  · let y (r : v892385 (Fin g) M) : w687479 :=
      w (fun i => (r.1 i).castLE ht, fun i => (r.2 i).castLE ht) 0
    have hy : w071700 M Ω = c • (e ∘ y) := funext fun r => by
      refine Eq.trans ?_ (h _ 0)
      rw [w944069 w976298, show w680086 (0 : v892385 (Fin g) N) = 0 by
        ext <;> simp [w680086], w886934, w071700,
          w881204]
      rfl
    refine ⟨y, fun r => ⟨_, _, rfl⟩, (w458158 hL h₄ e.injective he).2 ⟨Ω, w976298, c, c₀, hy⟩,
      fun l b => e.injective (mul_left_cancel₀ c₀ ?_)⟩
    rw [← h, w583316 hM hN w976298, hy, w924032, w328053, he]
  · obtain ⟨e, he⟩ := v219035.1 (h.w565431 hM)
    obtain ⟨Ω, w976298, c, c₀, hc⟩ := (w458158 hL h₄ e.injective he).1 h
    exact ⟨e, Ω, c, he, w976298, c₀, fun l b => by
      rw [w583316 hM hN w976298, hc, w924032, hw, w328053, he]⟩

theorem w054667 (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (v994059 β δ))
    (k₀ : k ≠ 0) (nine : 9 ∣ k) (dvd : q * q * R.factorial ∣ k) (w595605 : ∀ z ∈ K,
      w992508 ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : w687479 →+* PadicAlgCl p), ν < p → ‖ι (2 * v994059 β δ)‖ = 1)
    (real : w200862 (v248950 f B) φ) (hκ : ∀ i, φ (κ i) = β i)
    (short : ∀ z, w943029 H z → ∃ x ∈ v557460 f (v193216.w718459 B), φ x = z) :
    (∀ x ∈ w979313 g k κ q T δ H B ζ, ∃ c, x.v005351 φ β c ∧ c.v225906 K ν ∧
      c.w085875 K (2 * v994059 β δ) ∧
      c.w367364 K (3 * v994059 β δ) ∧ c.w514595 (φ ζ) q R) ∧
      ∀ m (c : w838412 g k m), c.v225906 K ν → c.w085875 K (2 * v994059 β δ) →
        c.w367364 K (3 * v994059 β δ) →
        c.w514595 (φ ζ) q R → c.v721114 H →
          ∃ x ∈ w979313 g k κ q T δ H B ζ, ∀ A : w440208 K, c.w012522 A →
            w807485 (x.2.2.v377247 β) A := by
  classical
  have num (v) : φ (∑ i, v i • κ i) = v994059 β v := by
    have (q : ℚ) : φ (algebraMap ℚ _ q) = q := eq_ratCast (φ.comp (algebraMap ℚ _)) q
    simp [v994059, Algebra.smul_def, hκ, this]
  have ne : ∑ i, δ i • κ i ≠ 0 :=
    fun e => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ
    (Subtype.ext ((num δ).symm.trans (by rw [e, map_zero]; rfl)))))
  have w156992 {w} := w762092 (ξ := φ ζ) (w := w) (N := 16 * k) (t := 16 * k * w019135 g k)
    (w380078 g (by omega)) (Dvd.dvd.mul_right (by omega) _) (dvd_mul_right _ _)
    (Nat.le_mul_of_pos_left _ (by positivity))
  simp only [w979313, w666200, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff, Fintype.mem_piFinset, w035732, zero_add]
  refine ⟨?_, fun m c valid two three w253013 small => ?_⟩
  · rintro _ ⟨⟨m, j⟩, -, ⟨⟨o, F⟩, v⟩, ⟨-, c, deep, y, -, a⟩, rfl⟩
    have := a.valid real hκ ne (num δ ▸ int) k₀ nine ⟨fun _ => num _ ▸ Subtype.mem _,
      fun _ _ => num _ ▸ Subtype.mem _⟩ w595605 (num δ ▸ unit)
    rw [num] at this
    exact ⟨_, ⟨rfl, fun _ => rfl, w444728 (funext fun _ => num _)
      (congrArg List.ofFn (funext₂ fun _ _ => num _))⟩, this.1, this.2.1, this.2.2, dvd, deep,
      w156992.2 _ ((w388594 real.injective).2 a.1.2) fun _ _ => w328053 ..⟩
  have : NeZero (16 * k * w019135 g k) := ⟨by simp [w019135, w100696, k₀]⟩
  obtain ⟨y', hy, null, w939384⟩ := w156992.1 w253013.table
  choose y my e₁ using fun r => short (y' r) (small.2 _ (.inl ((hy r).imp fun _ => .imp fun _ =>
    Eq.symm)))
  obtain rfl : φ ∘ y = y' := funext e₁
  choose v mv e₂ using fun i l => short _ (small.2 _ (.inr (.inl ⟨i, l, rfl⟩)))
  have coord {z} (m : z ∈ K) (h : w943029 H z) :
    ∃ u ∈ v193216.w610775 T ((H + 1) ^ (3 * n)), v994059 β u = z := by
    have e := congrArg Subtype.val (β.sum_repr ⟨z, m⟩)
    exact ⟨_, w091832 table (by rwa [e]), e⟩
  obtain ⟨z₁, z₂⟩ := valid.zero 0 rfl
  choose o w097175 e₃ using fun i => coord (valid.w129731.1 i) (small.2 _ (.inr (.inl ⟨i, 0, z₁ i⟩)))
  choose F mF e₄ using fun i μ => coord (valid.w129731.2 _ (c.w382262.get_mem i) μ)
    (small.2 _ (.inr (.inr ⟨_, c.w382262.get_mem i, μ, rfl⟩)))
  have w382262 : c.w382262 = List.ofFn fun i => v994059 β ∘ F i :=
    (List.ofFn_get _).symm.trans (congrArg _ (funext fun i => funext fun μ => (e₄ i μ).symm))
  have w118672 : w159529 φ ζ y c.classes.toFinset v (fun a => ∑ i, o a i • κ i) (fun a μ => ∑ i,
    F a μ i • κ i) = c := by
    have lt {i : Fin 8} : 2 * k * i < 16 * k := by nlinarith [i.2, k₀.bot_lt]
    refine (w838412.mk.injEq ..).mpr ⟨Set.coe_toFinset _, funext₂ fun l a =>
      (w328053 ..).trans (w939384 l a).symm,
      funext fun a => ?_, funext₂ e₂, funext fun i => (num _).trans (e₃ i),
      .trans (congrArg _ (funext₂ fun _ _ => num _)) w382262.symm⟩
    obtain ⟨a', u⟩ :
      ∃ a' : v892385 (Fin g) (16 * k), w881019 a' = (2 * k) • w881019 a :=
      ⟨(fun i => ⟨_, lt (i := a.1 i)⟩, fun i => ⟨_, lt (i := a.2 i)⟩), by
        simp [w881019, funext_iff]⟩
    rw [← z₂ a a' u, w939384, u, smul_smul, w631975, w328053,
      show w019135 g k / 8 = w019135 g k / (16 * k) * (2 * k) by
      rw [w019135, Nat.mul_div_cancel_left _ (by positivity)]
      exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)]
    rfl
  have size := small.1
  refine ⟨_, ⟨(m, c.w382262.length), ⟨le_add_self.trans (le_self_add.trans size),
    le_add_self.trans size⟩, ((o, F), v),
    ⟨⟨⟨w097175, mF⟩, mv⟩, _, fun a ha => Set.mem_toFinset.2 (w253013.exponent a ha), y, my,
      w056608 real hκ ne (num δ ▸ int) ((w388594 real.injective).1 null)
        (w118672.symm ▸ valid) ?_ ?_⟩,
    rfl⟩, w444728 (funext e₃).symm w382262⟩
  all_goals rwa [w118672, num]

omit [NumberField K] in
theorem w149701 (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (k₀ : k ≠ 0)
    (root : 2 * w019135 g k ^ 2 ≤ H) (field : w496151 T H B fun _ => True) (d : ℕ) :
    ∃ (s : ℕ) (f : Fin (s + 1) → ℤ) (κ : Fin n → w507421 f) (ζ : w507421 f)
      (φ : w507421 f →+* w687479),
      w200862 (v248950 f B) φ ∧ (∀ i, φ (κ i) = β i) ∧
        (∀ z, w943029 H z → ∃ x ∈ v557460 f (v193216.w718459 B), φ x = z) ∧
        IsPrimitiveRoot (φ ζ) (2 * w019135 g k ^ 2) ∧
          w409779 (w465648 T δ g k q d H B) = w813658 (v248950 f B) κ q d
            (w979313 g k κ q T δ H B ζ) := by
  have pos : 0 < 2 * w019135 g k ^ 2 := by
    unfold w019135 w100696
    positivity
  have mem := w004438 (S := w465648 T δ g k q d H B) (by
    obtain ⟨s, hs, f, hf, κ, w753216, split, -⟩ := field
    obtain ⟨φ, real, -, short⟩ := split.w305901 table
    have := NeZero.mk pos.ne'
    obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot w687479 (2 * w019135 g k ^ 2)
    obtain ⟨ζ, w052737, rfl⟩ := short ξ ⟨_, Polynomial.X_pow_sub_C_ne_zero pos 1,
      Polynomial.natDegree_X_pow_sub_C.trans_le root, fun i => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        split_ifs <;> omega, by simp [hξ.pow_eq_one]⟩
    replace hξ := hξ.of_map_of_injective real.injective
    exact ⟨_, Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_biUnion.2 ⟨f, hf,
      Finset.mem_image_of_mem _ (a := (κ, ζ))
      (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨w753216, w052737⟩, split, hξ.pow_eq_one, fun j hj =>
        hξ.pow_ne_one_of_pos_of_lt (Finset.mem_Ioo.1 hj).1.ne' (Finset.mem_Ioo.1 hj).2⟩)⟩⟩⟩)
  obtain ⟨s, -, mem⟩ := Finset.mem_biUnion.1 mem
  obtain ⟨f, -, mem⟩ := Finset.mem_biUnion.1 mem
  obtain ⟨⟨κ, ζ⟩, mem, e⟩ := Finset.mem_image.1 mem
  obtain ⟨-, split, one, ne⟩ := Finset.mem_filter.1 mem
  obtain ⟨φ, real, hκ, short⟩ := split.w305901 table
  exact ⟨s, f, κ, ζ, φ, real, hκ, short, (IsPrimitiveRoot.mk_of_lt ζ pos one fun j h₀ hj =>
    ne j (Finset.mem_Ioo.2 ⟨h₀, hj⟩)).map_of_injective real.injective, e.symm⟩

end w595962.w325710

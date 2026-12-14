import P.M57223
import P.M60332
import P.M46147
import P.M71032

namespace w595962.w325710

open w807688 w242173.K

variable {n : ℕ} {K : w870640} [NumberField K] {β : Module.Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ}
  (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) {δ : Fin n → ℚ} (δ₀ : δ ≠ 0) (int : IsIntegral ℤ (v994059 β δ))

omit [NumberField K] in
private theorem w110441 {g k m : ℕ} {c : w838412 g k m} {A : w589644 K} (h : c.w012522 A) {x : w965667}
    (origin : x.1 = List.ofFn c.origin) (w129731 : (∀ a ∈ x.1, a ∈ K) ∧ ∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K)
    (w382262 : ∀ y : Fin m → w340002, (∀ Q ∈ c.w382262, ∑ μ, Q μ * ∏ j, y (μ j) = 0) ↔
      ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0) : w807485 x A := by
  obtain rfl : x.1.length = m := by rw [origin, List.length_ofFn]
  obtain ⟨ch, p, q⟩ := h
  rw [← List.ofFn_injective ((List.ofFn_get _).trans origin)] at p
  exact ⟨w129731.1, w129731.2, ch, p, fun y => (q y).trans (and_congr_right' (w382262 y))⟩

omit [NumberField K] in
private theorem w444728 {g k m j : ℕ} {c : w838412 g k m} {o : Fin m → Fin n → ℚ} {F : Fin j → _ → Fin n → ℚ}
    (origin : c.origin = v994059 β ∘ o) (w382262 : c.w382262 = List.ofFn fun i => v994059 β ∘ F i) (A : w589644 K)
    (h : c.w012522 A) : w807485 ((w600780 o F).v377247 β) A := by
  refine w110441 h (origin ▸ List.map_ofFn) ⟨List.forall_mem_map.2 fun _ _ => Subtype.mem _,
    List.forall_mem_map.2 fun _ _ => List.forall_mem_map.2 fun _ _ => Subtype.mem _⟩ fun y => ?_
  simp only [w382262, w363232.v377247, w600780, List.map_ofFn, List.forall_mem_ofFn_iff, Function.comp_apply, List.sum_ofFn,
    Prod.map_fst, Prod.map_snd, id, List.prod_ofFn]
  exact forall_congr' fun i => Eq.congr_left (Fintype.sum_equiv finFunctionFinEquiv _ _ fun μ => by simp)

include table δ₀ int

theorem w334120 {k ν : ℕ} (k₀ : k ≠ 0) (nine : 9 ∣ k) (w595605 : ∀ z ∈ K, w992508 ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : w340002 →+* PadicAlgCl p), ν < p → ‖ι (2 * v994059 β δ)‖ = 1) (b : ℕ) {H B : ℕ}
    (field : w496151 T H B fun _ => True) :
    (∀ x ∈ w671104 T δ b k H B, ∃ g ≤ b, ∃ m, ∃ c : w838412 g k m, c.v225906 K ν ∧
      c.w085875 K (2 * v994059 β δ) ∧ c.w367364 K (3 * v994059 β δ) ∧
        ∀ A : w589644 K, c.w012522 A → w807485 (x.v377247 β) A) ∧
      ∀ g ≤ b, ∀ m (c : w838412 g k m), c.v225906 K ν → c.w085875 K (2 * v994059 β δ) →
        c.w367364 K (3 * v994059 β δ) → c.v721114 H → 2 * w019135 g k ^ 2 ≤ H →
          ∃ x ∈ w671104 T δ b k H B, ∀ A : w589644 K, c.w012522 A → w807485 (x.v377247 β) A := by
  classical
  have num {s} {f : Fin (s + 1) → ℤ} {φ : w507421 f →+* w340002} {κ : Fin n → w507421 f} (h : ∀ i, φ (κ i) = β i) (v) :
      φ (∑ i, v i • κ i) = v994059 β v := by
    have (q : ℚ) : φ (algebraMap ℚ _ q) = q := eq_ratCast (φ.comp (algebraMap ℚ _)) q
    simp [v994059, Algebra.smul_def, h, this]
  have ne {s} {f : Fin (s + 1) → ℤ} {φ : w507421 f →+* w340002} {κ : Fin n → w507421 f} (h : ∀ i, φ (κ i) = β i) :
      ∑ i, δ i • κ i ≠ 0 := fun e => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ
    (Subtype.ext ((num h δ).symm.trans (by rw [e, map_zero]; rfl)))))
  simp only [w671104, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff, Fintype.mem_piFinset]
  refine ⟨?_, fun g hg m c valid two three small root => ?_⟩
  · rintro _ ⟨⟨g, m, j⟩, ⟨hg, -⟩, ⟨o, F⟩, ⟨-, s, -, f, -, κ, -, split, ζ, -, y, -, c, v, -, a⟩, rfl⟩
    obtain ⟨φ, real, hκ, -⟩ := split.w305901 table
    have := a.valid real hκ (ne hκ) (num hκ δ ▸ int) k₀ nine ⟨fun _ => num hκ _ ▸ Subtype.mem _,
      fun _ _ => num hκ _ ▸ Subtype.mem _⟩ w595605 (num hκ δ ▸ unit)
    rw [num hκ] at this
    exact ⟨g, hg, m, _, this.1, this.2.1, this.2.2, w444728 (funext fun _ => num hκ _)
      (congrArg List.ofFn (funext₂ fun _ _ => num hκ _))⟩
  obtain ⟨s, hs, f, hf, κ, w753216, split, -⟩ := field
  obtain ⟨φ, real, hκ, short⟩ := split.w305901 table
  have M₀ : w019135 g k ≠ 0 := by simp [w019135, w100696, k₀]
  have : NeZero (16 * k * w019135 g k) := ⟨by simp [M₀, k₀]⟩
  obtain ⟨ζ', y', one, hy, null, w939384⟩ := w076268
    (w380078 g (le_trans (by decide) (Nat.le_of_dvd k₀.bot_lt nine)))
    (.mul_right (.mul_right (by decide) _) _) (dvd_mul_right _ _) (Nat.le_mul_of_pos_left _ (by positivity)) valid.w551539
  have pos : 0 < 2 * w019135 g k ^ 2 := by positivity
  obtain ⟨ζ, w052737, rfl⟩ := short ζ' ⟨_, Polynomial.X_pow_sub_C_ne_zero pos 1,
    Polynomial.natDegree_X_pow_sub_C.trans_le root, fun i => by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs <;> omega, by simp [one]⟩
  choose y my e₁ using fun r => short (y' r) (small.2 _ (.inl ((hy r).imp fun _ => .imp fun _ => Eq.symm)))
  obtain rfl : φ ∘ y = y' := funext e₁
  choose v mv e₂ using fun i l => short _ (small.2 _ (.inr (.inl ⟨i, l, rfl⟩)))
  have coord {z} (m : z ∈ K) (h : w943029 H z) : ∃ u ∈ w342339.box T ((H + 1) ^ (3 * n)), v994059 β u = z := by
    have e := congrArg Subtype.val (β.sum_repr ⟨z, m⟩)
    exact ⟨_, w091832 table (by rwa [e]), e⟩
  obtain ⟨z₁, z₂⟩ := valid.zero 0 rfl
  choose o w097175 e₃ using fun i => coord (valid.w129731.1 i) (small.2 _ (.inr (.inl ⟨i, 0, z₁ i⟩)))
  choose F mF e₄ using fun i μ => coord (valid.w129731.2 _ (c.w382262.get_mem i) μ)
    (small.2 _ (.inr (.inr ⟨_, c.w382262.get_mem i, μ, rfl⟩)))
  have w382262 : c.w382262 = List.ofFn fun i => v994059 β ∘ F i :=
    (List.ofFn_get _).symm.trans (congrArg _ (funext fun i => funext fun μ => (e₄ i μ).symm))
  have w118672 : w159529 φ ζ y c.classes.toFinset v (fun a => ∑ i, o a i • κ i) (fun a μ => ∑ i, F a μ i • κ i) = c := by
    have lt {i : Fin 8} : 2 * k * i < 16 * k := by nlinarith [i.2, k₀.bot_lt]
    refine (w838412.mk.injEq ..).mpr ⟨Set.coe_toFinset _, funext₂ fun l a => (w328053 ..).trans (w939384 l a).symm,
      funext fun a => ?_, funext₂ e₂, funext fun i => (num hκ _).trans (e₃ i),
      .trans (congrArg _ (funext₂ fun _ _ => num hκ _)) w382262.symm⟩
    obtain ⟨a', q⟩ : ∃ a' : w529675 (Fin g) (16 * k), w561525.up a' = (2 * k) • w561525.up a :=
      ⟨(fun i => ⟨_, lt (i := a.1 i)⟩, fun i => ⟨_, lt (i := a.2 i)⟩), by simp [w561525.up, funext_iff]⟩
    rw [← z₂ a a' q, w939384, q, smul_smul, w631975, w328053,
      show w019135 g k / 8 = w019135 g k / (16 * k) * (2 * k) by
      rw [w019135, Nat.mul_div_cancel_left _ (by positivity)]
      exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)]
    rfl
  have size := small.1
  refine ⟨_, ⟨(g, m, c.w382262.length), ⟨hg, le_add_self.trans (le_self_add.trans size), le_add_self.trans size⟩, (o, F),
    ⟨⟨w097175, mF⟩, s, hs, f, hf, κ, w753216, split, ζ, w052737, y,
    Fintype.mem_piFinset.2 my, _, v, Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 (mv i),
    w760133 real hκ (ne hκ) (num hκ δ ▸ int) ((w388594 real.injective).1 null) (w118672.symm ▸ valid) ?_ ?_⟩,
    rfl⟩, w444728 (funext e₃).symm w382262⟩
  all_goals rwa [w118672, num hκ]

theorem w067177 {k ν : ℕ} (k₀ : k ≠ 0) (nine : 9 ∣ k) (w595605 : ∀ z ∈ K, w992508 ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : w340002 →+* PadicAlgCl p), ν < p → ‖ι (2 * v994059 β δ)‖ = 1) (b H : ℕ) :
    ∃ out ∈ v547797 T δ b k H, (∀ x ∈ out, ∃ g ≤ b, ∃ m, ∃ c : w838412 g k m, c.v225906 K ν ∧
      c.w085875 K (2 * v994059 β δ) ∧ c.w367364 K (3 * v994059 β δ) ∧
        ∀ A : w589644 K, c.w012522 A → w807485 (x.v377247 β) A) ∧
      ∀ g ≤ b, ∀ m (c : w838412 g k m), c.v225906 K ν → c.w085875 K (2 * v994059 β δ) →
        c.w367364 K (3 * v994059 β δ) → c.v721114 H → 2 * w019135 g k ^ 2 ≤ H →
          ∃ x ∈ out, ∀ A : w589644 K, c.w012522 A → w807485 (x.v377247 β) A := by
  have ex : ∃ B, w496151 T H B fun _ => True := (w452641 table H).imp fun B ⟨s, a, f, b, κ, c, d⟩ =>
    ⟨s, a, f, b, κ, c, d, trivial⟩
  exact ⟨_, Part.mem_map _ (Nat.mem_rfind.2 ⟨by simpa using Nat.find_spec ex,
    fun h => by simpa using Nat.find_min ex h⟩),
    w334120 table δ₀ int k₀ nine w595605 unit b (Nat.find_spec ex)⟩

end w595962.w325710

module
public import P.M04957
public import P.M59972

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field
open w357961 w080701

variable {O : Type} [CommRing O] [IsDomain O] {D : Type} [Fintype D] [DecidableEq D]
  {m0 M v₁ v' w255117 q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] [NeZero w255117] [NeZero q]

private theorem w655950 (a : ℕ) (ha : a < m0 * M * v₁ * v') : a / (m0 * M) < v₁ * v' := by
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos (NeZero.pos m0) (NeZero.pos M))]
  calc a < m0 * M * v₁ * v' := ha
    _ = v₁ * v' * (m0 * M) := by ring

private theorem w583768 (a b : ℕ) (ha : a < m0 * M * v₁ * v') (hb : b < m0 * M * v₁ * v') :
    (a % (m0 * M * v₁) / (m0 * M) = b % (m0 * M * v₁) / (m0 * M) ∧
      ((a / (m0 * M * v₁) : ℕ) : ZMod v') = ((b / (m0 * M * v₁) : ℕ) : ZMod v')) ↔
      ((a / (m0 * M) : ℕ) : ZMod (v₁ * v')) = ((b / (m0 * M) : ℕ) : ZMod (v₁ * v')) := by
  have h1 : 0 < v₁ := NeZero.pos v₁
  have hA := w655950 a ha
  have hB := w655950 b hb
  have hA' : a / (m0 * M) / v₁ < v' := by
    rw [Nat.div_lt_iff_lt_mul h1]
    calc a / (m0 * M) < v₁ * v' := hA
      _ = v' * v₁ := mul_comm _ _
  have hB' : b / (m0 * M) / v₁ < v' := by
    rw [Nat.div_lt_iff_lt_mul h1]
    calc b / (m0 * M) < v₁ * v' := hB
      _ = v' * v₁ := mul_comm _ _
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, ← Nat.div_div_eq_div_mul a (m0 * M) v₁,
    ← Nat.div_div_eq_div_mul b (m0 * M) v₁, ZMod.natCast_eq_natCast_iff', ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hA', Nat.mod_eq_of_lt hB', Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB]
  constructor
  · rintro ⟨hm, hd⟩
    rw [← Nat.mod_add_div (a / (m0 * M)) v₁, ← Nat.mod_add_div (b / (m0 * M)) v₁, hm, hd]
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩

private theorem w165719 (x y : w778835 D (m0 * M * v₁ * v')) :
    (w847494 (m0 * M) (w035907 (m0 * M * v₁) x) = w847494 (m0 * M) (w035907 (m0 * M * v₁) y) ∧
      w625435 (m0 * M * v₁) v' x = w625435 (m0 * M * v₁) v' y) ↔
      (w521362 m0 M (v₁ * v') x).1 = (w521362 m0 M (v₁ * v') y).1 := by
  simp only [funext_iff, ← forall_and]
  refine forall_congr' fun j => ?_
  simp only [w847494, w035907, w625435, w521362, ZMod.val_natCast]
  exact w583768 (x j).val (y j).val (ZMod.val_lt _) (ZMod.val_lt _)

private theorem w608320 (x y : w778835 D (m0 * M * v₁ * v')) :
    w847494 (m0 * M) x = w847494 (m0 * M) y ↔ (w521362 m0 M (v₁ * v') x).1 = (w521362 m0 M (v₁ * v') y).1 := by
  simp only [funext_iff, w847494, w521362]
  refine forall_congr' fun j => ?_
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (w655950 _ (ZMod.val_lt (x j))),
    Nat.mod_eq_of_lt (w655950 _ (ZMod.val_lt (y j)))]

private theorem w751079 (x : w778835 D (m0 * M * v₁ * v')) (j : D) :
    (((w035907 (m0 * M * v₁) x j).val : ℕ) : ZMod m0) = (((x j).val : ℕ) : ZMod m0) := by
  simp only [w035907, ZMod.val_natCast]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ ⟨M * v₁, by ring⟩]

private theorem w446345 (c : Module.Basis D ℤ O) {q : ℕ} (z w : w778835 D q)
    (h : w136914 c z - w136914 c w ∈ Ideal.span {(m0 : O)}) (j : D) :
    (((z j).val : ℕ) : ZMod m0) = (((w j).val : ℕ) : ZMod m0) := by
  rw [← w830384 c m0] at h
  have hj := congrFun h j
  simp only [w909024, map_sub, Finsupp.coe_sub, Pi.sub_apply, w577046, Int.cast_sub, Int.cast_natCast,
    Pi.zero_apply, sub_eq_zero] at hj
  exact hj

private theorem w266139 {I : Ideal O} {c t : O} (hc : c ≠ 0) :
    c * t ∈ I * Ideal.span {c} ↔ t ∈ I := by
  rw [Ideal.mem_mul_span_singleton]
  constructor
  · rintro ⟨z, hz, w100591⟩
    have hzt : z = t := mul_right_cancel₀ hc (by rw [w100591, mul_comm])
    exact hzt ▸ hz
  · intro ht
    exact ⟨t, ht, mul_comm _ _⟩

private theorem w216449 (b : Module.Basis D ℤ O) (q : ℕ) (s t : O) :
    w909024 b q (s - t) = w909024 b q s - w909024 b q t := by
  simpa only [w011221] using map_sub (w074411 b q) s t

private theorem w815479 (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) {q : ℕ}
    (x : w778835 D q) : w136914 b' x = σ (w136914 b x) := by
  simp only [w136914, map_sum, map_zsmul, hb']

private theorem w932401 [CharZero O] {N₀ : ℕ} (t : O) :
    (m0 : O) * t ∈ Ideal.span {((m0 * N₀ : ℕ) : O)} ↔ t ∈ Ideal.span {(N₀ : O)} := by
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, Nat.cast_mul,
    mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 (NeZero.ne m0))]

private theorem w775845 {N₀ : ℕ} :
    Ideal.span {((m0 * N₀ : ℕ) : O)} ≤ Ideal.span {(m0 : O)} :=
  Ideal.span_singleton_le_span_singleton.2 ⟨N₀, by push_cast; ring⟩

private theorem w242017 (σ : O ≃+* O) (N₀ : ℕ) (t : O) :
    σ t ∈ Ideal.span {(N₀ : O)} ↔ t ∈ Ideal.span {(N₀ : O)} := by
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨σ.symm c, σ.injective ?_⟩
    rw [map_mul, map_natCast, RingEquiv.apply_symm_apply, hc]
  · rintro ⟨c, rfl⟩
    exact ⟨σ c, by rw [map_mul, map_natCast]⟩

def w047817 (b : Module.Basis D ℤ O) (𝔫 : Ideal O) (m0 M w255117 v' : ℕ) {q : ℕ} (x : w778835 D q) :
    (O ⧸ 𝔫) × (D → ℕ) × (D → ZMod v') :=
  (Ideal.Quotient.mk 𝔫 (w136914 b (w035907 w255117 x)), w847494 (m0 * M) (w035907 w255117 x), w625435 w255117 v' x)

def w104120 (b' : Module.Basis D ℤ O) (𝔫 : Ideal O) (m0 M : ℕ) {q : ℕ} (x : w778835 D q) :
    (O ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (w136914 b' x), w847494 (m0 * M) x)

section Map
variable {K : Type} [Field K]

theorem w596235 (hA : w255117 = m0 * M * v₁) (hq : q = w255117 * v') (b : Module.Basis D ℤ O) (ι : O →+* K) (hι : ι (m0 : O) ≠ 0) {𝔫 : Ideal O}
    (w577662 : 𝔫 = RingHom.ker ι * Ideal.span {(m0 : O)}) :
    Setoid.ker (w047817 b 𝔫 m0 M w255117 v') =
      Setoid.ker (fun x : w778835 D q => (ι (w136914 b (w645413 m0 M x)), w521362 m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst w577662
  have hm : (m0 : O) ≠ 0 := fun h => hι (by rw [h, map_zero])
  have hle : RingHom.ker ι * Ideal.span {(m0 : O)} ≤ Ideal.span {(m0 : O)} := Ideal.mul_le_right
  have key : ∀ x y : w778835 D (m0 * M * v₁ * v'), w521362 m0 M (v₁ * v') x = w521362 m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (w136914 b (w035907 (m0 * M * v₁) x)) =
        Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (w136914 b (w035907 (m0 * M * v₁) y)) ↔
        ι (w136914 b (w645413 m0 M x)) = ι (w136914 b (w645413 m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, w466913 (w255117 := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x, w466913 (w255117 := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub,
      ← mul_sub, w266139 hm, RingHom.mem_ker, map_sub, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [w047817, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hct⟩
    have hr : w521362 m0 M (v₁ * v') x = w521362 m0 M (v₁ * v') y := by
      refine Prod.ext ((w165719 x y).1 hct) (funext fun j => ?_)
      have hj := w446345 b _ _ (hle (Ideal.Quotient.eq.1 hc)) j
      rw [w751079, w751079] at hj
      exact hj
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (w165719 x y).2 (congrArg Prod.fst hr)⟩

theorem w915625 (hA : w255117 = m0 * M * v₁) (hq : q = w255117 * v') (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) (ι : O →+* K)
    (hι : ι (m0 : O) ≠ 0) {P : ℕ} (hσ : ∀ a, ι (σ a) = ι a ^ P) {𝔫 : Ideal O}
    (w577662 : 𝔫 = RingHom.ker ι * Ideal.span {(m0 : O)}) :
    Setoid.ker (w104120 b' 𝔫 m0 M) =
      Setoid.ker (fun x : w778835 D q => (ι (w136914 b (w645413 m0 M x)), w521362 m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst w577662
  have hm : (m0 : O) ≠ 0 := fun h => hι (by rw [h, map_zero])
  have hle : RingHom.ker ι * Ideal.span {(m0 : O)} ≤ Ideal.span {(m0 : O)} := Ideal.mul_le_right
  have hP : P ≠ 0 := by
    rintro rfl
    have h0 := hσ 0
    simp at h0
  have key : ∀ x y : w778835 D (m0 * M * v₁ * v'), w521362 m0 M (v₁ * v') x = w521362 m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (w136914 b' x) =
        Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (w136914 b' y) ↔
        ι (w136914 b (w645413 m0 M x)) = ι (w136914 b (w645413 m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, w815479 b b' σ hb' x, w815479 b b' σ hb' y, ← map_sub, w422874 (w255117 := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x,
      w422874 (w255117 := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub, ← mul_sub, map_mul, map_natCast,
      w266139 hm, RingHom.mem_ker, hσ, pow_eq_zero_iff hP, map_sub, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [w104120, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hcell⟩
    have hr : w521362 m0 M (v₁ * v') x = w521362 m0 M (v₁ * v') y :=
      Prod.ext ((w608320 x y).1 hcell)
        (funext fun j => w446345 b' x y (hle (Ideal.Quotient.eq.1 hc)) j)
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (w608320 x y).2 (congrArg Prod.fst hr)⟩

end Map

section Principal
variable [CharZero O]

theorem w435321 (hA : w255117 = m0 * M * v₁) (hq : q = w255117 * v') (b : Module.Basis D ℤ O) {N₀ : ℕ} (hN : N₀ ∣ M) {𝔫 : Ideal O}
    (w577662 : 𝔫 = Ideal.span {((m0 * N₀ : ℕ) : O)}) :
    Setoid.ker (w047817 b 𝔫 m0 M w255117 v') =
      Setoid.ker (fun x : w778835 D q => (w909024 b N₀ (w136914 b (w645413 m0 M x)), w521362 m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst w577662
  have key : ∀ x y : w778835 D (m0 * M * v₁ * v'), w521362 m0 M (v₁ * v') x = w521362 m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (w136914 b (w035907 (m0 * M * v₁) x)) =
        Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (w136914 b (w035907 (m0 * M * v₁) y)) ↔
        w909024 b N₀ (w136914 b (w645413 m0 M x)) = w909024 b N₀ (w136914 b (w645413 m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, w466913 (w255117 := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x, w466913 (w255117 := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub,
      ← mul_sub, w932401, ← w830384 b N₀, w216449, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [w047817, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hct⟩
    have hr : w521362 m0 M (v₁ * v') x = w521362 m0 M (v₁ * v') y := by
      refine Prod.ext ((w165719 x y).1 hct) (funext fun j => ?_)
      have hj := w446345 b _ _ (w775845 (Ideal.Quotient.eq.1 hc)) j
      rw [w751079, w751079] at hj
      exact hj
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (w165719 x y).2 (congrArg Prod.fst hr)⟩

theorem w913898 (hA : w255117 = m0 * M * v₁) (hq : q = w255117 * v') (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) {N₀ : ℕ}
    (hN : N₀ ∣ M) {𝔫 : Ideal O} (w577662 : 𝔫 = Ideal.span {((m0 * N₀ : ℕ) : O)}) :
    Setoid.ker (w104120 b' 𝔫 m0 M) =
      Setoid.ker (fun x : w778835 D q => (w909024 b N₀ (w136914 b (w645413 m0 M x)), w521362 m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst w577662
  have key : ∀ x y : w778835 D (m0 * M * v₁ * v'), w521362 m0 M (v₁ * v') x = w521362 m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (w136914 b' x) =
        Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (w136914 b' y) ↔
        w909024 b N₀ (w136914 b (w645413 m0 M x)) = w909024 b N₀ (w136914 b (w645413 m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, w815479 b b' σ hb' x, w815479 b b' σ hb' y, ← map_sub, w422874 (w255117 := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x,
      w422874 (w255117 := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub, ← mul_sub, map_mul, map_natCast, w932401,
      w242017, ← w830384 b N₀, w216449, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [w104120, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hcell⟩
    have hr : w521362 m0 M (v₁ * v') x = w521362 m0 M (v₁ * v') y :=
      Prod.ext ((w608320 x y).1 hcell)
        (funext fun j => w446345 b' x y (w775845 (Ideal.Quotient.eq.1 hc)) j)
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (w608320 x y).2 (congrArg Prod.fst hr)⟩

end Principal

end w883580.Field

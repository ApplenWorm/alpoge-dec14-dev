module

public import P.M91504
public import P.M84511

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w660292
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w521121 {κ : Type} [Fintype κ] (A : κ → w131897 → Prop) :
    v780494 (fun o => ∃ i, A i o) ≤ ∑ i, v780494 (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset κ), {o | A i o} := by ext; simp
  unfold v780494
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem w577046 {D : Type} [Fintype D] [DecidableEq D] {O : Type} [CommRing O]
    (b : Module.Basis D ℤ O) {n : ℕ} (x : w778835 D n) (j : D) : b.repr (w883580.Field.w136914 b x) j = ((x j).val : ℤ) := by
  unfold w883580.Field.w136914
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

private theorem w662881 (E : w541013 L) (r : ℕ) {q : ℕ} (X : w131897 → w778835 E.w.D q) (o : w131897) (j : E.w.D) :
    E.v163401 r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  classical
  simp only [w541013.v163401, w909024]
  rw [w577046]

private theorem w595755 (E : w541013 L) (hE : E.v364617 1) {m r a b : ℕ} (ha : E.v886155 m r a) (hb : E.v886155 m r b)
    (ha0 : 0 < a) (w055743 : 0 < b) :
    (Fintype.card E.w.D : ℝ) * (((E.P ^ r : ℕ) : ℝ) * ((a : ℝ) + b) / ((a : ℝ) * b)) ≤ E.sc.τ / 32 := by
  obtain ⟨⟨⟨-, w665466⟩, -, -, w874779, hlo, -⟩, -⟩ := E.w654594
  obtain ⟨hcR, hZT, -⟩ := hE
  have hT := E.sc.w487912
  have w857782 : (1 : ℝ) ≤ E.sc.T := by linarith
  have w195375 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ w857782 (by omega)) w874779
  have w813904 : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) hlo
  have w206306 : 0 < E.sc.lo := by nlinarith
  have w814361 : 0 < E.g.β := by linarith
  have hτ : E.g.β⁻¹ ≤ E.sc.τ := w665466
  have w460004 := E.w982104
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < E.P ^ Fintype.card E.w.D := Nat.lt_pow_self (by unfold w541013.P; omega)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ ((E.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast h1.le
    exact h2.trans E.pow_le
  have w650637 : E.Z ≤ E.sc.T := by simpa using hZT
  have w053036 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.w512968
    unfold w541013.Υ
    push_cast
    exact this
  have w280692 : 0 < (E.Υ : ℝ) := lt_of_lt_of_le (by positivity) w053036
  have hq : ∀ c : ℕ, E.v886155 m r c → 0 < c → ((E.P ^ r : ℕ) : ℝ) / c ≤ 1 / E.sc.lo ^ 4 := by
    intro c hc hc0
    have h1 : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ c := by exact_mod_cast hc.2.1
    have w697155 : (0 : ℝ) < c := by exact_mod_cast hc0
    rw [div_le_div_iff₀ w697155 (by positivity)]
    have h4 : E.sc.lo ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) (E.P ^ r)]
  have hsplit : ((E.P ^ r : ℕ) : ℝ) * ((a : ℝ) + b) / ((a : ℝ) * b) =
      ((E.P ^ r : ℕ) : ℝ) / a + ((E.P ^ r : ℕ) : ℝ) / b := by
    have : (0 : ℝ) < a := by exact_mod_cast ha0
    have : (0 : ℝ) < b := by exact_mod_cast w055743
    field_simp
    ring
  rw [hsplit]
  have h2 : ((E.P ^ r : ℕ) : ℝ) / a + ((E.P ^ r : ℕ) : ℝ) / b ≤ 2 / E.sc.lo ^ 4 := by
    have e2 : 2 / E.sc.lo ^ 4 = 1 / E.sc.lo ^ 4 + 1 / E.sc.lo ^ 4 := by ring
    linarith [hq a ha ha0, hq b hb w055743]
  have hdn : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h3 : (Fintype.card E.w.D : ℝ) * (2 / E.sc.lo ^ 4) ≤ E.sc.τ / 32 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have w040100 : (E.g.β * E.sc.T) ^ 4 ≤ E.sc.lo ^ 4 := pow_le_pow_left₀ (by positivity) w813904 4
    have w607208 : 1 ≤ E.sc.τ * E.g.β := by
      have := mul_le_mul_of_nonneg_right hτ w814361.le
      rwa [inv_mul_cancel₀ w814361.ne'] at this
    have w008945 : (64 : ℝ) ≤ E.sc.T ^ 3 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3)
    have w216720 : 64 * E.sc.T ≤ E.sc.T ^ 4 := by
      calc 64 * E.sc.T ≤ E.sc.T ^ 3 * E.sc.T := mul_le_mul_of_nonneg_right w008945 (by linarith)
        _ = E.sc.T ^ 4 := by ring
    have w877520 : 1 ≤ E.g.β ^ 3 := one_le_pow₀ (by linarith)
    have w551961 : 0 < E.sc.τ := by
      have := E.sc.w282656; exact this
    have w456038 : E.sc.τ * (E.g.β * E.sc.T) ^ 4 ≤ E.sc.τ * E.sc.lo ^ 4 := mul_le_mul_of_nonneg_left w040100 w551961.le
    have w475049 : E.sc.τ * (E.g.β * E.sc.T) ^ 4 = (E.sc.τ * E.g.β) * (E.g.β ^ 3 * E.sc.T ^ 4) := by ring
    have w303567 : E.sc.T ^ 4 ≤ (E.sc.τ * E.g.β) * (E.g.β ^ 3 * E.sc.T ^ 4) := by
      have h5 : E.sc.T ^ 4 ≤ E.g.β ^ 3 * E.sc.T ^ 4 := le_mul_of_one_le_left (by positivity) w877520
      have w911673 := mul_le_mul w607208 h5 (by positivity) (by positivity)
      simpa using w911673
    linarith [hd, w650637, w216720]
  exact (mul_le_mul_of_nonneg_left h2 hdn).trans h3

theorem w731247 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q q' : ι → ℕ) [∀ z, NeZero (q z)]
      [∀ z, NeZero (q' z)] (X : ∀ z, w131897 → w778835 E.w.D (q z)), (∀ z, E.v886155 m r (q z)) →
      (∀ z, E.v886155 m r (q' z)) → E.w295295 X →
      ∃ X' : ∀ z, w131897 → w778835 E.w.D (q' z), E.w295295 X' ∧
        ∀ z, v780494 (fun o => E.v163401 r (X z) o ≠ E.v163401 r (X' z) o) ≤ E.sc.τ / 32 := by
  refine ⟨1, fun E hE ι _ _ m r q q' _ _ X hq hq' hX => ?_⟩
  classical
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  choose φ hφ using fun z => w371026.w638511 (q z) (q' z) (E.P ^ r)
  obtain ⟨W, w527015, w603770⟩ := w264918 ((z : ι) → w778835 E.w.D (q' z)) hX.1
  have w286148 : w369767 (v908891 W fun o z => X z o) := w250976.2 ⟨w527015, hX, w603770⟩
  let G : ((z : ι) → w778835 E.w.D (q' z)) × ((z : ι) → w778835 E.w.D (q z)) ≃
      ((z : ι) → w778835 E.w.D (q' z)) × ((z : ι) → w778835 E.w.D (q z)) :=
    { toFun := fun p => (fun z j => (φ z (p.2 z j, p.1 z j)).1, fun z j => (φ z (p.2 z j, p.1 z j)).2)
      invFun := fun p => (fun z j => ((φ z).symm (p.1 z j, p.2 z j)).2,
        fun z j => ((φ z).symm (p.1 z j, p.2 z j)).1)
      left_inv := fun p => by ext z j <;> simp
      right_inv := fun p => by ext z j <;> simp }
  have hG := w063112.w523873 w286148 G
  let X' : ∀ z, w131897 → w778835 E.w.D (q' z) := fun z o j => (φ z (X z o j, W o z j)).1
  refine ⟨X', w063112.w812984 (E' := fun o => (G (W o, fun z => X z o)).2) hG, fun z => ?_⟩
  let H : ((z : ι) → w778835 E.w.D (q' z)) × ((z : ι) → w778835 E.w.D (q z)) ≃
      ((z : ι) → E.w.D → ZMod (q z) × ZMod (q' z)) :=
    { toFun := fun p z j => (p.2 z j, p.1 z j)
      invFun := fun f => (fun z j => (f z j).2, fun z j => (f z j).1)
      left_inv := fun p => rfl
      right_inv := fun f => rfl }
  have h1 := w063112.w523873 w286148 H
  have h2 := ((w834876 (E := fun z o => H (v908891 W (fun o z => X z o) o) z)).1 h1).1 z
  have w721131 : ∀ j, w369767 (fun o => (X z o j, W o z j)) := fun j =>
    ((w834876 (E := fun j o => (X z o j, W o z j))).1 h2).1 j
  have hres : ∀ o, E.v163401 r (X z) o ≠ E.v163401 r (X' z) o → ∃ j,
      (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r)) := by
    intro o h
    by_contra hc
    push Not at hc
    apply h
    funext j
    rw [w662881, w662881, hc j]
  have hj : ∀ j, v780494 (fun o => (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) ≤
      ((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) / ((q z : ℝ) * q' z) := by
    intro j
    have he : v780494 (fun o => (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) =
        w932335.v780494 (fun p : ZMod (q z) × ZMod (q' z) =>
          (((φ z p).1.val : ℤ) : ZMod (E.P ^ r)) ≠ ((p.1.val : ℤ) : ZMod (E.P ^ r))) :=
      w063112.w134808 (w721131 j) (fun p : ZMod (q z) × ZMod (q' z) =>
        (((φ z p).1.val : ℤ) : ZMod (E.P ^ r)) ≠ ((p.1.val : ℤ) : ZMod (E.P ^ r)))
    rw [he]
    unfold w932335.v780494
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    have hc := hφ z
    have w190203 : (0 : ℝ) < (q z : ℝ) * q' z := by
      have := NeZero.pos (q z); have := NeZero.pos (q' z); positivity
    rw [Nat.cast_mul, div_le_div_iff_of_pos_right w190203]
    have hc' : (((Finset.univ.filter fun p : ZMod (q z) × ZMod (q' z) =>
        (((φ z p).1.val : ℤ) : ZMod (E.P ^ r)) ≠ ((p.1.val : ℤ) : ZMod (E.P ^ r))).card : ℕ) : ℝ) ≤
        ((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) := by exact_mod_cast hc
    convert hc' using 3
    ext p
    simp
  have hfin := w595755 E hE (hq z) (hq' z) (NeZero.pos _) (NeZero.pos _)
  calc v780494 (fun o => E.v163401 r (X z) o ≠ E.v163401 r (X' z) o)
      ≤ v780494 (fun o => ∃ j, (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) :=
        measureReal_mono fun o ho => hres o ho
    _ ≤ ∑ j, v780494 (fun o => (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) :=
        w521121 _
    _ ≤ ∑ _j : E.w.D, ((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) / ((q z : ℝ) * q' z) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = (Fintype.card E.w.D : ℝ) * (((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) / ((q z : ℝ) * q' z)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ E.sc.τ / 32 := hfin

end w920300.w541013.w660292

end

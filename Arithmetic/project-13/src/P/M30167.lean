import P.M31223
import P.M39454
import P.M03917
import P.M34801
import P.M88399

namespace w439130.w906888
open w357961

theorem w928681 (A : v746865) (P : Nat.Primes) :
    ∃ r : v760493 A.tow058570 (A.w546284 P) (w637941 P), ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (t : Matrix κ ι (w637941 P)) (S : A.M.Sub ι),
      w322504.w553964 (M := r.res.M) ((r.red S).map (t.map fun x => x ^ (P : ℕ))) =
          w322504.w553964 (M := r.res.M) ((r.red S).map t) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r, hr⟩ := w074383 (K' := w637941 P)
      (w977193 (ZMod P) (w488772 A P))
  exact ⟨r, fun t S => by simpa only [ZMod.card] using hr t S⟩

noncomputable def w656312 (A : v746865) (P : Nat.Primes) :
    v760493 A.tow058570 (A.w546284 P) (w637941 P) :=
  (w928681 A P).choose

noncomputable def _root_.w357961.v746865.w905805 (A : v746865) : v746865 :=
  { A with
    res := fun P => (w656312 A P).res
    red := fun P => (w656312 A P).red
    w884336 := fun P => (w656312 A P).w884336
    w391139 := fun P => (w656312 A P).w391139
    w009409 := fun P => (w656312 A P).w009409
    w099784 := fun P => (w656312 A P).w099784
    w738573 := fun P => (w656312 A P).w738573 }

theorem w391135 (A : v746865) : w347031 A.w905805 :=
  fun P _ _ _ _ t S => (w928681 A P).choose_spec t S

def _root_.w357961.v622112.w905805 {A : v746865} (d : v622112 A) : v622112 A.w905805 :=
  { d with }

theorem w487609 : w963912 :=
  fun ⟨A⟩ => ⟨A.w905805, w391135 A⟩

end w439130.w906888

section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w439130.w906888
open w357961 v747052

section Closed
variable (T : v556251) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

theorem v556251.w417227 {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {X : T.Sub κ}
    (hX : X ∈ T.C κ) : X.v663963 (w996693 ℤ e) ∈ T.C ι := by
  classical
  rw [← Sub.w922803 (w057119 e) (by simpa using w057119 e.symm)]
  exact T.w944867 _ X hX

def w829677 (ι : Type) [Fintype ι] : Sublattice ((T.tov747052.v440608 n).Sub ι) where
  carrier := {A | flat A ∈ T.C (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (T.C _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (T.C _).infClosed hA hB

def w839746 (t : ℝ) {ι : Type} [Fintype ι] (A : (T.tov747052.v440608 n).Sub ι) : (T.tov747052.v440608 n).Sub ι :=
  flat.symm (T.w857491 t (flat A))

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem w157052 {A : (T.tov747052.v440608 n).Sub ι} : A ∈ w829677 T n ι ↔ flat A ∈ T.C (ι × n) := Iff.rfl

omit [DecidableEq n] [Nonempty n] in
theorem w246638 (t : ℝ) (A : (T.tov747052.v440608 n).Sub ι) : flat (w839746 T n t A) =
    T.w857491 t (flat A) :=
  flat.apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem w682123 (t : ℝ) (ι : Type) [Fintype ι] :
    flat (w839746 T n t ((w917783 n T.o).pow ι)) = T.w857491 t (T.o.pow (ι × n)) := by
  rw [w246638, w913261]

omit [DecidableEq n] [Nonempty n] in
theorem w774041 (ι : Type) [Fintype ι] : w009464 T.tow738040 n ι ≤ w829677 T n ι :=
  fun _ hA => T.w455080 _ hA

omit [DecidableEq n] [Nonempty n] in
theorem w237214 (ι : Type) [Fintype ι] : ⊥ ∈ w829677 T n ι := by
  rw [w157052, OrderIso.map_bot]
  exact T.bot_mem' _

omit [DecidableEq n] [Nonempty n] in
theorem w059767 (t : Matrix κ ι ℤ) (A : (T.tov747052.v440608 n).Sub ι) (hA : A ∈ w829677 T n ι) :
    A.map t ∈ w829677 T n κ := by
  rw [w157052, w933898]
  exact T.w944867 _ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem w915605 (t : Matrix κ ι ℤ) (A : (T.tov747052.v440608 n).Sub ι) (hA : A ∈ w829677 T n ι)
    (B : (T.tov747052.v440608 n).Sub κ) (hB : B ∈ w829677 T n κ) : A ⊓ B.v663963 t ∈ w829677 T n ι := by
  rw [w157052, OrderIso.map_inf, w624433]
  exact T.w088030 _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem w133806 (A : (T.tov747052.v440608 n).Sub ι) (hA : A ∈ w829677 T n ι)
    (B : (T.tov747052.v440608 n).Sub κ)
    (hB : B ∈ w829677 T n κ) : A.w530411 B ∈ w829677 T n (ι ⊕ κ) := by
  rw [w157052, w046031]
  exact v556251.w417227 T _ (T.w576429 _ hA _ hB)

omit [DecidableEq n] [Nonempty n] in
theorem w523816 (t : ℝ) (A : (T.tov747052.v440608 n).Sub ι) (hA : A ∈ w829677 T n ι) :
    w839746 T n t A ∈ w829677 T n ι := by
  rw [w157052, w246638]
  exact T.w647272 t _ hA

omit [DecidableEq n] [Nonempty n] in
theorem w639565 (t : ℝ) (A : w009464 T.tow738040 n ι) :
    w839746 T n t A.1 = (w744357 T.tow738040 n (-t) ι A).1 := flat.injective <| by
  rw [w246638, w474662]
  exact T.w056433 t ⟨flat A.1, A.2⟩

omit [DecidableEq n] [Nonempty n] in
theorem w469718 (t : ℝ) (ht : 0 ≤ t) (A : (T.tov747052.v440608 n).Sub ι) (hA : A ∈ w829677 T n ι) :
    w839746 T n t A ≤ A := by
  rw [← flat.le_iff_le, w246638]
  exact T.w181628 t ht _ hA

omit [DecidableEq n] [Nonempty n] in
theorem w406810 (t φ : ℝ) (A : (T.tov747052.v440608 n).Sub ι) (hA : A ∈ w829677 T n ι) :
    w839746 T n t A ⊔ w839746 T n φ ((w917783 n T.o).pow ι) =
      w839746 T n t (A ⊔ w839746 T n (φ - t) ((w917783 n T.o).pow ι)) := flat.injective <| by
  rw [OrderIso.map_sup, w246638, w682123, w246638, OrderIso.map_sup,
      w682123]
  exact T.w774946 t φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem w873374 (φ : ℝ) (A : (T.tov747052.v440608 n).Sub ι) (hA : A ∈ w829677 T n ι) :
    A ⊔ w839746 T n φ ((w917783 n T.o).pow ι) ∈ w009464 T.tow738040 n ι := by
  rw [w423951, OrderIso.map_sup, w682123]
  exact T.w830435 φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem w413244 (A : (T.tov747052.v440608 n).Sub ι) (hA : A ∈ w829677 T n ι)
    (B : (T.tov747052.v440608 n).Sub ι)
    (hB : B ∈ w829677 T n ι) : w120074 T.tow961244 n A B = ⨆ φ : ℕ, w120074 T.tow961244 n
      (A ⊔ B ⊔ w839746 T n φ ((w917783 n T.o).pow ι))
          (B ⊔ w839746 T n φ ((w917783 n T.o).pow ι)) := by
  simp only [w120074, OrderIso.map_sup, w682123]
  rw [← ENNReal.iSup_div, T.w317171 _ hA _ hB]

omit [DecidableEq n] [Nonempty n] in
theorem w007482 (A : ℕ → (T.tov747052.v440608 n).Sub ι) (hA : ∀ k, A k ∈ w009464 T.tow738040 n ι)
    (h : ∀ k, A k = A (k + 1) ⊔ w839746 T n k ((w917783 n T.o).pow ι)) :
    ∃ B ∈ w829677 T n ι, ∀ k : ℕ, B ⊔ w839746 T n k ((w917783 n T.o).pow ι) = A k := by
  obtain ⟨B, hB, hk⟩ := T.limit (fun k => flat (A k)) hA fun k => by
    rw [h k, OrderIso.map_sup, w682123]
  refine ⟨flat.symm B, by rw [w157052, OrderIso.apply_symm_apply]; exact hB, fun k =>
      flat.injective ?_⟩
  rw [OrderIso.map_sup, OrderIso.apply_symm_apply, w682123]
  exact hk k

omit [DecidableEq n] in
theorem w640256 (A : (T.tov747052.v440608 n).Sub ι) (hA : A ∈ w009464 T.tow738040 n ι) :
    Tendsto (fun φ : ℝ => w120074 T.tow961244 n A (w839746 T n (-φ) ((w917783 n T.o).pow ι)) +
      w120074 T.tow961244 n (w839746 T n φ ((w917783 n T.o).pow ι)) A) atTop (𝓝 0) := by
  simp only [w120074, w682123, ← ENNReal.add_div]
  exact (w481825 (n := n)).2 (T.tails _ hA)

def v556251.v440608 : v556251 where
  tow738040 := w738040.v440608 T.tow738040 n
  C := w829677 T n
  w455080 := w774041 T n
  bot_mem' := w237214 T n
  w944867 := fun {_ _} [_] [_] t A hA => w059767 T n t A hA
  w088030 := fun {_ _} [_] [_] t A hA B hB => w915605 T n t A hA B hB
  w576429 := fun {_ _} [_] [_] A hA B hB => w133806 T n A hA B hB
  w857491 := w839746 T n
  w647272 := fun t {_} [_] A hA => w523816 T n t A hA
  w056433 := fun t {_} [_] A => w639565 T n t A
  w181628 := fun t ht {_} [_] A hA => w469718 T n t ht A hA
  w774946 := fun t φ {_} [_] A hA => w406810 T n t φ A hA
  w830435 := fun φ {_} [_] A hA => w873374 T n φ A hA
  w317171 := fun {_} [_] A hA B hB => w413244 T n A hA B hB
  limit := fun {_} [_] A hA h => w007482 T n A hA h
  tails := fun {_} [_] A hA => w640256 T n A hA

def v556251.w431863 : w073616 T (v556251.v440608 T n) n where
  e _ _ := flat
  map t S := by rw [w123822]; exact w933898 t S
  comap t S := by rw [w123822]; exact w624433 t S
  rel S S' := w398662 _
  o ι _ := w913261 ι
  mem _ := Iff.rfl
  w857491 t _ _ S := w246638 T n t S
end Closed

theorem w478982 : w644126 := fun T n _ _ _ => ⟨v556251.v440608 T n, ⟨v556251.w431863 T n⟩⟩

end w439130.w906888

end

end

section

open w357961
open scoped ENNReal

namespace w439130.w906888

private theorem w805897 {ι κ : Type} (n : Type) [DecidableEq n] (f : κ → ι) :
    w499643 n (w996693 ℤ f) = w996693 ℤ (Prod.map f id : κ × n → ι × n) := by
  classical
  ext k i
  obtain ⟨k, j⟩ := k
  obtain ⟨i, j'⟩ := i
  by_cases hj : j = j' <;> by_cases hi : i =
      f k <;> simp [w499643, w996693, Prod.ext_iff, hj, hi, eq_comm]

private theorem w972888 {M : v747052 ℤ} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n]
    [DecidableEq n] (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) :
    X.v663963 (w499643 n (w996693 ℤ Sum.inl)) ⊓ Y.v663963 (w499643 n (w996693 ℤ Sum.inr)) =
      (X.w530411 Y).map (w996693 ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [w805897, w805897]
  ext y
  simp only [v747052.Sub.v105341, Submodule.mem_inf, v747052.Sub.w336600, v747052.Sub.w708436,
      v747052.Sub.w509559]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨y ∘ (Equiv.sumProdDistrib ι κ n).symm, ⟨h1, h2⟩, funext fun p => by simp⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩

section Power
variable {T T' : v556251} {n : Type} [Fintype n] [DecidableEq n] (h : w073616 T T' n)
  (a : T.w696799 (w354531 v642603))

private def w985674 (g : w354531 v642603) {ι : Type} [Fintype ι] (S : T'.Sub ι) : T'.Sub ι :=
  (h.e ι).symm (a.app g (h.e ι S))

private theorem w579094 (g : w354531 v642603) {ι : Type} [Fintype ι] (S : T'.Sub ι) :
    h.e ι (w985674 h a g S) = a.app g (h.e ι S) :=
  (h.e ι).apply_symm_apply _

private theorem w207173 {ι κ : Type} [Fintype ι] [Fintype κ] (S : T'.Sub ι) (B : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.w530411 B) = ((h.e ι S).w530411 (h.e κ B)).map
        (w996693 ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [v747052.Sub.w747032, OrderIso.map_inf, h.comap, h.comap, w972888]

end Power

theorem w436314 : w078573 := by
  intro T T' n _ _ _ h a
  have card : (Fintype.card n : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hC : ∀ {ι : Type} [Fintype ι] {S : T'.Sub ι}, S ∈ T'.C ι → h.e ι S ∈ T.C (ι × n) :=
    fun hS => (h.mem _).1 hS
  refine ⟨{
    app := w985674 h a
    mem := ?_, one := ?_, mul := ?_, rel := ?_, o := ?_, sup := ?_, map := ?_, w088030 := ?_,
    w530411 := ?_, w857491 := ?_ }, fun g ι _ S => w579094 h a g S⟩
  · intro g ι _ S hS
    exact (h.mem _).2 (by rw [w579094]; exact a.mem g _ (hC hS))
  · intro ι _ S hS
    apply (h.e ι).injective
    rw [w579094, a.one _ (hC hS)]
  · intro g k ι _ S hS
    apply (h.e ι).injective
    simp only [w579094]
    exact a.mul g k _ (hC hS)
  · intro g ι _ S hS S' hS'
    have e := h.rel (w985674 h a g S) (w985674 h a g S')
    rw [w579094, w579094, a.rel g _ (hC hS) _ (hC hS'), ← h.rel S S'] at e
    exact (ENNReal.mul_right_inj card (ENNReal.natCast_ne_top _)).1 e
  · intro g ι _
    apply (h.e ι).injective
    rw [w579094, h.o, a.o]
  · intro g ι _ S hS S' hS'
    apply (h.e ι).injective
    simp only [w579094, OrderIso.map_sup]
    exact a.sup g _ (hC hS) _ (hC hS')
  · intro g ι κ _ _ t S hS
    apply (h.e κ).injective
    simp only [w579094, h.map]
    exact a.map g _ _ (hC hS)
  · intro g ι κ _ _ t S hS B hB
    apply (h.e ι).injective
    simp only [w579094, OrderIso.map_inf, h.comap]
    exact a.w088030 g _ _ (hC hS) _ (hC hB)
  · intro g ι κ _ _ S hS B hB
    apply (h.e (ι ⊕ κ)).injective
    simp only [w579094, w207173]
    rw [a.map g _ _ (T.w576429 _ (hC hS) _ (hC hB)), a.w530411 g _ (hC hS) _ (hC hB)]
  · intro g t ι _ S hS
    apply (h.e ι).injective
    simp only [w579094, h.w857491]
    exact a.w857491 g t _ (hC hS)

end w439130.w906888

end

namespace w439130.w906888
open w357961 NumberField Module v896959

section
variable {A : v746865} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : w493996 A.tow058570 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

private theorem w923742 (p : Nat.Primes) {x : 𝓞 𝔽} {m : ℤ} (hx : x ≠ 0) (hm : m ≠ 0)
    (w527694 : ¬ ((p : ℕ) : ℤ) ∣ m) (hxm : x ∣ (m : 𝓞 𝔽)) :
        A.w546686 p (w404150 ω ι x) (E.st.e ι S) = 0 := by
  obtain ⟨y, hy⟩ := hxm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hy
    exact hm hy
  have h := w058238 E S p hx hy0
  rw [← hy, w458846 E S p hm, padicValInt.eq_zero_of_not_dvd w527694] at h
  simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero] at h
  exact (add_eq_zero.1 h.symm).1

private theorem w774480 (p : Nat.Primes) {x : 𝓞 𝔽} (hx : x ≠ 0) (k : ℕ) :
    A.w546686 p (w404150 ω ι (x ^ k)) (E.st.e ι S) =
        k * A.w546686 p (w404150 ω ι x) (E.st.e ι S) := by
  induction k with
  | zero =>
    have h := w458846 E S p (q := 1) one_ne_zero
    simpa using h
  | succ k ih =>
    rw [pow_succ, w058238 E S p (pow_ne_zero k hx) hx, ih]
    push_cast
    ring
end

theorem w517052 : w786476 := by
  intro char w395860 A 𝔽 _ _ ω E ℓ ι _ _ S a hS ha
  show A.w546686 ℓ (w404150 ω ι a) (E.st.e ι S) = _
  have hw : A.v968609 (E.st.e ι S) := (w395860 A 𝔽 ω E).1 ι S hS
  have hℓ : (ℓ : ℕ).Prime := ℓ.2
  have : Fact (ℓ : ℕ).Prime := ⟨hℓ⟩
  have w579870 : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  have w716609 : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  obtain ⟨h, M, α, β, m, hh, hab, hα, hm, w364097, hβ⟩ := w072798 (ℓ : ℕ) hℓ ha
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, zero_mul])
  have w814361 : β ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, mul_zero])
  have tβ := w923742 E S ℓ w814361 hm w364097 hβ
  have w105254 : ((ℓ : ℕ) : ℤ) ^ M ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.ne_zero)
  have w860583 : α ∣ ((((ℓ : ℕ) : ℤ) ^ M : ℤ) : 𝓞 𝔽) := by
    push_cast
    exact hα
  have tα : ∀ p : Nat.Primes, p ≠ ℓ → A.w546686 p (w404150 ω ι α) (E.st.e ι S) = 0 := by
    intro p hp
    refine w923742 E S p hα0 w105254 ?_ w860583
    intro hdvd
    have h' : (p : ℕ) ∣ (ℓ : ℕ) ^ M := by exact_mod_cast hdvd
    exact hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 hℓ).1 (p.2.dvd_of_dvd_pow h')))
  have w449696 : Algebra.norm ℤ α ∣ ((ℓ : ℕ) : ℤ) ^ (M * finrank ℚ 𝔽) := by
    obtain ⟨γ, hγ⟩ := w860583
    refine ⟨Algebra.norm ℤ γ, ?_⟩
    rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
        RingOfIntegers.rank,
      pow_mul]
  have w791995 : (Algebra.norm ℤ α).natAbs ∣ (ℓ : ℕ) ^ (M * finrank ℚ 𝔽) := by
    have := Int.natAbs_dvd_natAbs.2 w449696
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).1 w791995
  have w029613 : padicValInt (ℓ : ℕ) (Algebra.norm ℤ α) = j := by
    rw [padicValInt, hj, padicValNat.prime_pow]
  have w447181 : |((Algebra.norm ℤ α : ℤ) : ℝ)| = ((ℓ : ℕ) : ℝ) ^ j := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hj]
    push_cast
    rfl
  have w609077 : w370835 α = j * Real.log (ℓ : ℕ) / finrank ℚ 𝔽 := by
    rw [w370835, v023688, w447181, max_eq_right (one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le)),
        Real.log_pow]
  have hτ := w443765 E S char hw hα0
  rw [v746865.v918804, tsum_eq_single ℓ (fun p
      hp => by rw [v746865.w868590, tα p hp, ENNReal.toReal_zero, mul_zero]),
    v746865.w868590, w609077] at hτ
  have hα' : (A.w546686 ℓ (w404150 ω ι α) (E.st.e ι S)).toReal = j * w322504.w553964 S := by
    field_simp at hτ
    nlinarith [hτ]
  have w462571 := w774480 E S ℓ ha h
  rw [hab, w058238 E S ℓ hα0 w814361, tβ, add_zero] at w462571
  have w688553 : (h : ℝ) * (A.w546686 ℓ (w404150 ω ι a) (E.st.e ι S)).toReal = j * w322504.w553964 S := by
    rw [← hα', w462571, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have w205049 : ¬ ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ β := by
    intro hdvd
    obtain ⟨γ, hγ⟩ := hβ
    have h1 : Algebra.norm ℤ β ∣ m ^ finrank ℚ 𝔽 := by
      refine ⟨Algebra.norm ℤ γ, ?_⟩
      rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
          RingOfIntegers.rank]
    exact w364097 ((Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow (hdvd.trans h1))
  have w045145 : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have w573381 : h * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by
    have e := congrArg (fun z => padicValInt (ℓ : ℕ) (Algebra.norm ℤ z)) hab
    simp only [map_mul, map_pow] at e
    rw [padicValInt.mul (Algebra.norm_ne_zero_iff.2 hα0) (Algebra.norm_ne_zero_iff.2 w814361), w029613,
      padicValInt.eq_zero_of_not_dvd w205049, add_zero, padicValInt, Int.natAbs_pow,
      padicValNat.pow] at e
    rw [← e]
    rfl
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have key : (A.w546686 ℓ (w404150 ω ι a) (E.st.e ι S)).toReal =
      padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) * w322504.w553964 S := by
    have hv' : (h : ℝ) * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by exact_mod_cast w573381
    apply mul_left_cancel₀ hh'.ne'
    rw [w688553, ← hv']
    ring
  rw [← key, ENNReal.ofReal_toReal (w497228 E S hw ℓ a)]

end w439130.w906888

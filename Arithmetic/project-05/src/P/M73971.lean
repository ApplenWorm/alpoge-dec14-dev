import P.M39785
import P.M05962
import P.M96372
import P.M87860
import P.M16529

section

open w403962.v724242 w403962.w732699
namespace w595962

open Matrix

def w744872 (s g L i : ℕ) : ℕ := L / s ^ g / s ^ i % s

def w625787 (s g L i : ℕ) : ℕ := L % s ^ g / s ^ i % s

def v325453 (s g : ℕ) (f f' : ℕ → ℕ) : ℕ :=
  ((List.range g).map fun i => f' i * s ^ i).sum + s ^ g * ((List.range g).map fun i =>
    f i * s ^ i).sum

def w930221 (g N M : ℕ) {R : Type} [CommRing R] (ζ : R) (W : ℕ → ℕ → R) (L B : ℕ) : Prop :=
  let u := fun i => M / N * w744872 N g B i
  let u' := fun i => M / N * w625787 N g B i
  let l := w744872 (N * M) g L
  let l' := w625787 (N * M) g L
  W L B * ζ ^ ((List.range g).map fun i =>
    u' i * l i + M * ((l i + u i) / M * ((l' i + u' i) % M))).sum =
    ζ ^ ((List.range g).map fun i => u i * l' i + M ^ 2 * ((l i + u i) / M * ((l' i + u' i) / M)) +
      M * ((l' i + u' i) / M * ((l i + u i) % M))).sum *
        W (v325453 (N * M) g (fun i => (l i + u i) % M) fun i => (l' i + u' i) % M) 0

variable {g N M s : ℕ}

private theorem w894966 (f : ℕ → ℕ) : ((List.range g).map f).sum = ∑ i : Fin g, f i :=
  Finset.sum_range f

theorem w753958 (b : v892385 (Fin g) s) (i : Fin g) :
    w744872 s g (w865754 b) i = b.1 i ∧
      w625787 s g (w865754 b) i = b.2 i :=
  ⟨congrArg (fun c : v892385 (Fin g) s =>
    (c.1 i : ℕ)) ((w418408.v686755 g s).symm_apply_apply b),
    congrArg (fun c : v892385 (Fin g) s =>
      (c.2 i : ℕ)) ((w418408.v686755 g s).symm_apply_apply b)⟩

theorem w052982 {f f' : ℕ → ℕ} (b : v892385 (Fin g) s) (h : ∀ i : Fin g, f i = b.1 i ∧
    f' i = b.2 i) :
    v325453 s g f f' = w865754 b := by
  simp [v325453, w894966, w865754, h]

theorem w125004 [NeZero M] (hM : N ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w021954 Ω)
    {W : ℕ → ℕ → ℂ}
    (w697876 : ∀ r : v892385 (Fin g) M,
      w071700 M Ω r = W (v325453 (N * M) g (w744872 M g (w865754 r))
      (w625787 M g (w865754 r))) 0) (l : v892385 (Fin g) (N * M))
        (b : v892385 (Fin g) N) :
    w930221 g N M (w244397 (1 / M ^ 2)) W (w865754 l) (w865754 b) ↔
      v779970 N Ω (v422919 M (w881019 l)) b = W (w865754 l)
        (w865754 b) := by
  obtain ⟨j, hj⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (hj ▸ NeZero.ne M)
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have M₁ : (M : ℝ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have d : M / N = j := by rw [hj, Nat.mul_div_cancel_left _ N₀.bot_lt]
  let r : v892385 (Fin g) M :=
    (fun i => Fin.ofNat M (l.1 i + j * b.1 i), fun i => Fin.ofNat M (l.2 i + j * b.2 i))
  let q : (Fin g → ℤ) × (Fin g → ℤ) :=
    (fun i => ((l.1 i + j * b.1 i) / M : ℕ), fun i => ((l.2 i + j * b.2 i) / M : ℕ))
  have w348245 (c : ℕ) : (c : ℝ) / N = j * c / M := by
    rw [div_eq_div_iff N₁ M₁, hj]
    push_cast
    ring
  have one (a c : ℕ) :
    (M : ℝ)⁻¹ * ((a : ℤ) : ℝ) + c / N = ((a + j * c) % M : ℕ) / M +
    (((a + j * c) / M : ℕ) : ℤ) := by
    have : (((a + j * c) % M : ℕ) : ℝ) + M * ((a + j * c) / M : ℕ) = a + j * c := by
      exact_mod_cast Nat.mod_add_div _ M
    rw [w348245, Int.cast_natCast, Int.cast_natCast]
    field_simp
    linarith
  have e : v422919 M (w881019 l) + w680086 b = w680086 r + w099752
    q := Prod.ext (funext fun i => one _ _) (funext fun i => one _ _)
  have power (n : ℕ) (t : ℂ) : w244397 t ^ n = w244397 (n * t) := by
    rw [w244397, w244397, ← Complex.exp_nat_mul, mul_left_comm]
  have col := w697876 r
  simp only [v325453, w894966, w753958] at col
  simp only [w930221, v325453, w894966, w753958, d]
  erw [← col]
  rw [eq_comm, ← div_eq_iff (pow_ne_zero _ (w232323 _))]
  refine iff_of_eq (congrArg (· = _) ?_)
  rw [div_eq_iff (pow_ne_zero _ (w232323 _)), w944069 h, w360844, e,
    w510129 h, ← w667545, ← w928827, ← mul_assoc,
    ← w928827, mul_right_comm, power, power, ← w928827, w071700]
  congr 2
  simp only [w040172, dotProduct, w680086, w348245, v422919, w099752,
    w881019, q, r, Fin.val_ofNat, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, Int.cast_natCast, Nat.cast_sum, Int.cast_sum, Int.cast_mul,
      Complex.ofReal_sub,
    Complex.ofReal_sum, Complex.ofReal_one, one_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize (l.1 i + j * b.1 i) / M = a, (l.2 i + j * b.2 i) / M = a', (l.1 i + j * b.1 i) % M = c,
    (l.2 i + j * b.2 i) % M = c'
  push_cast
  field_simp
  ring

theorem v219035 [NeZero M] {ζ : w687479} :
    IsPrimitiveRoot ζ (2 * M ^ 2) ↔ ∃ e : w687479 →+* ℂ, e ζ = w244397 (1 / M ^ 2) := by
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have p : IsPrimitiveRoot (w244397 (1 / M ^ 2)) (2 * M ^ 2) := by
    convert Complex.isPrimitiveRoot_exp _ (NeZero.ne (2 * M ^ 2)) using 1
    rw [w244397]
    congr 1
    push_cast
    field_simp
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => (h ▸ p).of_map_of_injective e.injective⟩
  have : Algebra.IsAlgebraic ℚ w687479 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, he⟩ :=
    (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) ℂ ζ).ge (Polynomial.mem_rootSet.2
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ζ), by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat h (NeZero.pos _),
        Polynomial.cyclotomic_eq_minpoly_rat p (NeZero.pos _), minpoly.aeval]⟩)
  exact ⟨e, he⟩

end w595962

end

section

open w403962.w864268 w403962.v227629 w403962.w732699
namespace w595962

open Matrix Polynomial

theorem w826864 {L : w982096} [NumberField L] {e E g} (X : w366926 L e E (Fin g))
    {p : ℕ} [Fact p.Prime] {ε : w456366 →+* PadicAlgCl p} (t : p ≠ 2)
    {r : ℕ} (r₀ : r ≠ 0) (w763354 : 8 ∣ r) (u : w418408.w057728 ε fun b : v892385 (Fin g) r =>
      X.θ (w560311 b)) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (E' : ℚ → F) (θ' : w882018 (Fin g) → F),
      w418408.w530511 E' θ' ∧
      w388622 2 θ' ∧ w908955 E' ∧ ∀ τ q, q ≠ 0 → w171965 ε q τ.1 →
        w913578 X.Φ τ 32 → ∀ a a' : w882018 (Fin g), X.Φ τ a = a' →
        ∃ c, ∀ b, w880829 4 E' θ' a b ^ q = c * w880829 4 E' θ' a' b := by
  have h := w418408.w465632 X.w457948
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := w227741 ε
  obtain ⟨m, ϑ, m0, hθ, w794211⟩ := w418408.w745329 hR hρ t h w763354 r₀ u
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (w418408.w651928 h s).le⟩
  have k := w418408.w374742 ρ h (e := w) m0 (fun _ => rfl) hθ
  have t' := w418408.w943691 (F := F) t
  have s := k.w760372 t' w763354 r₀ w794211
  have un {x : R} : ρ x ≠ 0 ↔ ‖ε x‖ = 1 := by
    rw [Ne, hρ, not_lt, ((hR _).1 x.2).ge_iff_eq]
  have k' : w418408.w530511 (fun s => ε (E s)) fun a => ε (ϑ a) :=
    w418408.w374742 (ε.comp R.subtype) h (e := w) m0 (fun _ => rfl) hθ
  have two : ‖(2 : PadicAlgCl p)‖ = 1 := by
    rw [← map_ofNat (ε.comp R.subtype) 2]
    exact (un (x := 2)).1 ((map_ofNat ρ 2).trans_ne t')
  have ne (a) : ∃ b : v892385 (Fin g) 4, ε (ϑ (a + w560311 b)) ≠ 0 := by
    obtain ⟨b, o⟩ :=
      Function.ne_iff.1 (X.w457948.sg.w023966 (m := 4) (by
        decide) four_ne_zero (w940000 ((4 : ℚ)⁻¹ • a)))
    rw [w552837.w317088 X.w457948, w880829, show 4 • (4 : ℚ)⁻¹ • a = a by
      module, hθ] at o
    exact ⟨b, fun z => o (by simp [(map_eq_zero ε).1 z])⟩
  have s' := w418408.w969534 k t' s fun a => by
    obtain ⟨b, o⟩ :=
      w418408.w260663 k' two (w418408.w651928 h) (fun a =>
      (hR _).1 (ϑ a).2)
      (fun a d => (s a d).imp fun b o => ⟨o.1, un.1 o.2⟩) ne a
    exact ⟨b, un.2 o⟩
  refine ⟨F, _, inferInstance, _, _, k, s', fun m hm => ?_, fun τ q q₀ f fx a a' u => ?_⟩
  · have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have p1 : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_
        (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.w457948.ex, w244397]
      congr 1
      push_cast
      ring
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic m ρ]
    exact (p1.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : w882018 (Fin g) → v892385 (Fin g) 4 → R,
      (∀ a b, w880829 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧ ∀ a b,
        w880829 4 E X.θ a b = m * x a b :=
    ⟨fun a b => w (w126535 (w560311 b) (4 • a)) * ϑ (4 • a + w560311 b),
      fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [w880829, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨y, hy⟩ := w418408.w166097 X fx u
  simp only [v]
  refine (w418408.w212649 hR hρ q₀ f (κ := y * m / τ.1 m) (fun b => ?_) (by
    simpa only [v] using w418408.w414200 k s' a)
    (by simpa only [v] using w418408.w414200 k s' a')).imp fun _ => And.right
  have := hy b
  rw [v', v', map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero τ.1).2 m0), mul_comm, this, mul_assoc]

variable {L : w982096} [NumberField L] {e : w456366 →+* ℂ} {E : ℚ →
    w456366} {g p : ℕ} (X : w366926 L e E (Fin g)) [Fact p.Prime]
  {ε : w456366 →+* PadicAlgCl p} (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (w763354 : 8 ∣ r)
include t r₀ w763354

theorem w462288 (u : w418408.w057728 ε fun b : v892385 (Fin g) r =>
    X.θ (w560311 b)) {τ} (f : w171965 ε 1 τ.1)
    (fx : w913578 X.Φ τ 32) {N} (n : ¬ p ∣ N) : w913578 X.Φ τ N := fun y o => by
  obtain ⟨F, _, _, E, θ, h, s, prim, k⟩ := w826864 X t r₀ w763354 u
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', e⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, w⟩ := k τ 1 one_ne_zero f fx a a' e.symm
  exact e.symm.trans (w418408.w042584 h (w418408.w943691 t) s
    prim (mt (CharP.cast_eq_zero_iff F p N).1 n) (by
    rw [e, smul_sub, ← map_nsmul, o, map_zero, sub_zero]) (funext fun b =>
      (pow_one _).symm.trans (w b))).symm

theorem w444672 (u : ∀ τ : w558530 L, w171965 ε 1 τ.1 → ∀ j,
    w913578 X.Φ τ (2 ^ j)) :
    w418408.w057728 ε fun b : v892385 (Fin g) r => X.θ (w560311 b) := fun c => by
  obtain ⟨a, -, z, m⟩ :=
    w111487 X.w691979 X.w457948 (fun d =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 d)) ε u
  obtain ⟨b, hb, q⟩ := (m (w560311 c)).2
  obtain ⟨d, hd⟩ := w559830 r₀ (c := w560311 c + b) (by
    rw [smul_add]
    exact add_mem (w664965 r₀ c) (w116467
      (.trans (by decide) w763354) hb))
  have := (w418408.w465632 X.w457948).w178655.w443008 (w560311 d) _ hd
  rw [add_sub_cancel] at this
  rw [this, map_mul, norm_mul,
    w418408.w651928 (w418408.w465632 X.w457948), one_mul] at q
  refine ⟨d, ?_, fun o => z (by simpa [o] using q.symm), fun d' => q ▸ (m _).1⟩
  convert sub_mem (w116467 (by
    decide : 2 ∣ 4) hb) (nsmul_mem hd 4) using 1
  module

end w595962

end

import P.M39785
import P.M79136
import P.M46261
import P.M87371

section

section
open w403962.v227629 w403962.w732699
open Matrix Module
noncomputable section
namespace w403962.w864268.w552837

variable {K M L : w982096} [NumberField K] [NumberField M] [NumberField L] {A : w667230 K}
    {e : w456366 →+* ℂ}
  {ε : ℚ → w456366} {g l : ℕ} {X : w366926 M e ε (Fin g)}
    {π : w882018 (Fin g) →+ w316265 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → w882018 n →ₗ[ℚ] w882018 (Fin g)}

structure w943462 (X : w366926 M e ε (Fin g))
    (π : w882018 (Fin g) →+ w316265 A) (W : Matrix n n ℂ)
    (φ : ι → w882018 n →ₗ[ℚ] w882018 (Fin g)) (l : ℕ) : Prop where
  w774495 : w054684 A X π
  sg : w021954 W
  iso : w250265 W X.Ω φ l
  w069986 : ∀ x : ι → w882018 (Fin g), ∃ a, ∀ i, φ i a = x i
  low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ w429632 n
  up : ∀ a ∈ w429632 n, ∀ i, π (l • φ i a) = 0

def w895582 (ε : ℚ → w456366) (π : w882018 (Fin g) →+ w316265 A) (φ : ι →
    w882018 n →ₗ[ℚ] w882018 (Fin g)) (γ : w558530 K) :
    Prop :=
  w075739 A ε γ ∧ ∃ c : ℕ, c ≠ 0 ∧
    ∀ (N : ℕ) (U : w882018 (Fin g) →ₗ[ℚ] w882018 (Fin g)), c ∣ N →
    (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (w126535 a b)) = ε (w126535 (U a) (U b))) →
    ∃ U' : w882018 n →ₗ[ℚ] w882018 n, (∀ i a, φ i (U' a) = U (φ i a)) ∧
      ∀ a, 8 • a ∈ w429632 n → U' a - a ∈ w429632 n

def w992508 {C : Type} [AddCommGroup C] (w : w558530 K → C → C) (m : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (i : w456366 →+* PadicAlgCl p) (γ : w558530 K), m < p →
    w171965 i 1 γ.1 →
    ∀ (N : ℕ) y, ¬ p ∣ N → N • y = 0 → w γ y = y

end w403962.w864268.w552837

end

end

section
open w403962.v227629 w403962.w732699
open Matrix Module
noncomputable section
namespace w403962.w864268.w552837

variable {K M : w982096} {A B C : w667230 K} {e : w456366 →+* ℂ} {ε : ℚ →
    w456366} {g : ℕ} {π : w882018 (Fin g) →+ w316265 A}
variable {l : ℕ}

theorem w377229 {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] [Fintype ι]
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ} {φ : ι → w882018 n →ₗ[ℚ] w882018 n'} {N : ℕ}
      (h : w250265 Ω Ω' φ N)
    (w976298 : w021954 Ω) (w492681 : w021954 Ω') :
      ∃ T : ι → w340506 n → w340506 n', (∀ i a, T i (w940000 a) = w940000 (φ i a)) ∧
      ∀ F, w547856 Ω' 1 F → w547856 Ω 1 (fun a => ∏ i, F (T i a)) ∧ ∀ w,
        (∀ i, w360844 1 (w940000 (φ i w)) F = F) →
        w360844 1 (w940000 w) (fun a => ∏ i, F (T i a)) = fun a => ∏ i, F (T i a) := by
  choose T hT using fun i => w322212 (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, w040172 (T i x) (T i y) = w040172 x y :=
    fun x y => w985038.induction_on₂
    (p := fun x y => ∑ i, w040172 (T i x) (T i y) = w040172 x y)
    (isClosed_eq (by unfold w040172; fun_prop) (by
      unfold w040172; fun_prop)) (fun a b => by
      simp only [hT, w333700]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨w547856.v227210 w976298 (l := fun _ => 1) (fun _ =>
    w492681)
    (fun _ => hu) (fun i => (T i).toLinearMap) A (fun i x => w985038.induction_on
      (p := fun x => w635763 Ω' (T i x) = A i *ᵥ w635763 Ω x) x
      (isClosed_eq (by unfold w635763 w903786; fun_prop) (by
        unfold w635763 w903786; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun w hw => funext fun x => ?_⟩⟩
  rw [w360844, ← s, Complex.ofReal_sum, Finset.mul_sum,
    show ∀ f : ι → ℂ, w244397 (∑ i, f i) = ∏ i, w244397 (f i) from fun f => by
      rw [w244397, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT]
  exact congrFun (hw i) _

end w403962.w864268.w552837

end

end

section
open w403962.v227629 w403962.w732699
open Matrix Module
noncomputable section
namespace w403962.w864268.w552837

variable {K M L : w982096} [NumberField K] [NumberField M] [NumberField L] {A : w667230 K}
    {e : w456366 →+* ℂ}
  {ε : ℚ → w456366} {g l : ℕ} {X : w366926 M e ε (Fin g)}
    {π : w882018 (Fin g) →+ w316265 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → w882018 n →ₗ[ℚ] w882018 (Fin g)}

theorem w943462.w451279 (z : w943462 X π W φ l) :
    ∃ c θ, w246677 e W c ε θ ∧ ∀ γ : w558530 K, w895582 ε π φ γ → ∀ N : ℕ, N ≠ 0 →
      ∃ U, w765458 ε θ γ.1 N U ∧
      ∀ a, N • a ∈ w429632 _ → ∀ i, γ • π (φ i a) = π (φ i (U a)) := by
  classical
  have h := z.w774495
  have s := z.sg
  have iso := z.iso
  obtain ⟨d₀, G, y2⟩ :
    ∃ (d : ℂ) (G : w882018 n → w456366), ∀ a, w498431 W (w940000 a) = d * e (G a) :=
    let ⟨_, _, d, _, _, k⟩ := iso.w681398 s X.w457948
    ⟨d, _, k⟩
  obtain ⟨β, hβ⟩ := w229436 ⟨s, X.w457948.ex, y2⟩ 0
  have w747348 := w664965 two_ne_zero β
  generalize w560311 β = b at w747348 hβ
  have w586492 : G b ≠ 0 := fun z => hβ (by simp [w804079, z])
  obtain ⟨c, θ, w457948, w507880⟩ : ∃ c θ, w246677 e W c ε θ ∧ θ b = 1 :=
    ⟨d₀ * e (G b), fun a => G a / G b,
    ⟨s, X.w457948.ex, fun a => by rw [y2, mul_assoc, ← map_mul, mul_div_cancel₀ _ w586492]⟩, div_self w586492⟩
  have c0 := left_ne_zero_of_mul (w229436 w457948 0).choose_spec
  have t' : w282979 2 ε θ := w282979.v074346 e.injective (RingHom.id _) c0 (by
    convert w280147 s two_ne_zero using 2
    exacts [w457948.ex _, (w457948.w456816 _).symm])
  obtain ⟨R, r₁, r₂⟩ := w377229 iso s X.w457948.sg
  refine ⟨c, θ, w457948, fun γ ⟨f, k, w450000, hk⟩ N w314287 => ?_⟩
  have : Countable w456366 := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ w456366 := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ w456366).trans (by simp))
  obtain ⟨σ, hσ⟩ := w205222 e (e.comp (γ.1 : w456366 →+* w456366))
  replace hσ : ∀ x, σ (e x) = e (γ.1 x) := hσ
  obtain ⟨F, f₁, f₂, f₃⟩ := h.w243049 f
  have w702372 := iso.ne
  obtain ⟨J, w513829⟩ : ∃ J, J = 16 * l * N := ⟨_, rfl⟩
  obtain ⟨U, d, hU⟩ := f₃ (k * (l * J)) (by rw [w513829]; positivity)
  obtain ⟨U', pu, fx⟩ := hk _ U (dvd_mul_right _ _) fun a m => ⟨(hU a m).1, (hU a m).2.2⟩
  have lv : ∀ a, J • a ∈ w429632 _ → ∀ i, π ((k * (l * J)) • φ i a) = 0 := fun a m i => by
    rw [mul_smul, map_nsmul, mul_smul, ← map_nsmul (φ i),
      show π (l • φ i _) = 0 from z.up _ m i, smul_zero]
  have ul : ∀ a ∈ w429632 _, U' a ∈ w429632 _ :=
    fun a m => by simpa using add_mem (fx a (nsmul_mem m 8)) m
  have w410163 := w423754 t' (Finset.univ : Finset ι)
  have sg : ∀ a, J • a ∈ w429632 _ → ∀ a', J • a' ∈ w429632 _ →
    γ.1 (ε (w126535 a a')) = ε (w126535 (U' a) (U' a')) :=
    fun a m a' m' => by
      rw [← iso.sum, ← iso.sum (U' a), w410163, w410163, map_prod]
      exact Finset.prod_congr rfl fun i _ => by
        rw [pu, pu, (hU _ (lv a m i)).2.2 _ (lv a' m' i)]
  obtain ⟨V', hV⟩ := w322212 U'
  have m0 : 16 * l ≠ 0 := by positivity
  have := NeZero.mk m0
  have w072722 : ∀ x, ∃ a ∈ w429632 n, w940000 a = w099752 x := fun x =>
    (w877994 (w545310 x)).imp fun a k =>
      ⟨w145018.2 ⟨x, k⟩, k⟩
  have w903079 : 16 * l ∣ J := w513829 ▸ dvd_mul_right _ _
  obtain ⟨d', hd⟩ := w599606 (σ := σ) (m := 16 * l) s s ⟨8 * l, by
    ring⟩ (r₂ _ X.w457948.sg.w515119).1
    (r₂ F f₁).1 (by
      obtain ⟨β, k⟩ := w229436 X.w457948 0
      obtain ⟨a, ha⟩ := z.w069986 fun _ => w560311 β
      refine Function.ne_iff.2 ⟨w940000 a, Finset.prod_ne_zero_iff.2 fun i _ => ?_⟩
      rw [r₁, ha, X.w457948.w456816]
      intro o
      refine k ?_
      rw [w804079, map_mul, mul_left_comm, zero_add, o, mul_zero])
    (fun x => by
      obtain ⟨a, m, q⟩ := w072722 x
      rw [← q, ← w329547]
      refine (r₂ _ X.w457948.sg.w515119).2 _ fun i => ?_
      obtain ⟨y, p⟩ := w145018.1 (nsmul_mem (iso.den i a m) 8)
      rw [map_nsmul, show 16 * l = 2 * (8 * l) by
        ring, mul_smul, w329547, mul_smul, p]
      exact w995127 X.w457948.sg y)
    (fun x => by
      obtain ⟨a, m, q⟩ := w072722 x
      rw [← q, ← w329547]
      refine (r₂ F f₁).2 _ fun i => ?_
      rw [map_nsmul, mul_smul]
      exact f₂ _ (z.up a m i))
    V'.toLinearMap (((w429632 _).comap (nsmulAddMonoidHom J)).map
      w164141.toAddMonoidHom)
    (c := ∏ _i : ι, σ X.c * d)
    (fun x => by
      obtain ⟨a, m, q⟩ := w072722 x
      obtain ⟨a, rfl⟩ := w860462 two_ne_zero a
      obtain ⟨y, p⟩ :=
        w145018.1 (fx a (w348580 (by
          decide) m))
      refine ⟨y, ?_⟩
      rw [w340534, w896139, ← p, ← q, Int.cast_ofNat,
        ← Nat.cast_ofNat (R := ℝ), ← w329547,
        ← w146870, smul_sub, add_sub_cancel, ← map_nsmul]
      exact hV _)
    (fun x x' p => by
      obtain ⟨a, m, q⟩ := w072722 x
      obtain ⟨a', m', q'⟩ := w072722 x'
      obtain ⟨a, rfl⟩ := w860462 m0 a
      rw [← q, ← q', ← w329547] at p
      obtain rfl : U' a = a' := nsmul_right_injective m0
        ((map_nsmul U' _ _).symm.trans (w034020 ((hV _).symm.trans p)))
      obtain ⟨y, o⟩ :=
        w145018.1 (w249960
        (a := a) fun w n => by
        obtain ⟨j, hj⟩ := w639137 m' (ul w n)
        have u := congrArg (fun t => t * t) (sg a (w348580 w903079 m) w
          (nsmul_mem n _))
        beta_reduce at u
        rw [← map_mul, ← t'.add, ← t'.add, hj, ← two_mul (j : ℚ), w506375 t',
          map_eq_one_iff _
          γ.1.injective] at u
        obtain ⟨i, hi⟩ := w739347 (r := (w126535 a w : ℚ)) (by
          rw [← map_one e, ← u, w457948.ex]
          push_cast
          rw [two_mul])
        exact ⟨i, by exact_mod_cast hi⟩)
      exact ⟨y, by rw [← q, w329547, o]⟩)
    (by
      rintro _ ⟨a, m, rfl⟩
      change σ (∏ i, w498431 X.Ω (R i (w940000 a))) = _ * ∏ i, F (R i (V' (w940000 a)))
      rw [hV, map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [r₁, r₁, X.w457948.w456816, map_mul, hσ, (hU _ (lv a m i)).2.1, pu, mul_assoc])
    (by
      rintro _ ⟨a, m, rfl⟩ _ ⟨a', m', rfl⟩
      change σ (w244397 (w040172 (w940000 a) (w940000 a'))) = w244397
        (w040172 (V' (w940000 a)) (V' (w940000 a')))
      rw [hV, hV, w333700, w333700, Complex.ofReal_ratCast,
        Complex.ofReal_ratCast, ← w457948.ex, ← w457948.ex,
        hσ, sg a m a' m'])
    (fun x => (w072722 x).imp fun a k => ⟨nsmul_mem k.1 J, k.2⟩)
    fun β => ⟨w560311 β,
      w348580 w903079 (w664965 m0 β),
      w859355 β⟩
  have key : ∀ a, J • a ∈ w429632 _ → σ c * e (γ.1 (θ a)) = d' * c * e (θ (U' a)) :=
    fun a m => by
    have : σ (w498431 W (w940000 a)) = d' * w498431 W (V' (w940000 a)) :=
      hd _ ⟨a, m, rfl⟩
    rwa [hV, w457948.w456816, w457948.w456816, map_mul, hσ, ← mul_assoc] at this
  have w450000 := key b (w348580 (Dvd.dvd.trans ⟨8 * l, by ring⟩ w903079) w747348)
  obtain ⟨w, w247127, w187560, w850106⟩ := w149068 t' two_ne_zero fx w747348
  rw [w187560, t'.w443008 b w w247127, w850106, w507880, one_mul, map_one, map_one, mul_one, mul_one] at w450000
  have up : ∀ {a : w882018 n}, N • a ∈ w429632 _ → J • a ∈ w429632 _ :=
    w348580 (w513829 ▸ dvd_mul_left _ _)
  refine ⟨U', ⟨ul, fun a m => ⟨e.injective (mul_left_cancel₀ ((_root_.map_ne_zero σ).2 c0) ?_),
    fun a' m' => sg a (up m) a' (up m')⟩⟩, fun a m i => (hU _ (lv a (up m) i)).1.trans
      (congrArg π (pu i a).symm)⟩
  rw [key a (up m), w450000]

end w403962.w864268.w552837

end

end

section
open w403962.v227629 w403962.w732699
open Matrix Module
noncomputable section
namespace w403962.w864268.w552837

variable {K M L : w982096} [NumberField K] [NumberField M] [NumberField L] {A : w667230 K}
    {e : w456366 →+* ℂ}
  {ε : ℚ → w456366} {g l : ℕ} {X : w366926 M e ε (Fin g)}
    {π : w882018 (Fin g) →+ w316265 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → w882018 n →ₗ[ℚ] w882018 (Fin g)}
omit [NumberField K] [NumberField M]

theorem w054684.w554820 (h : w054684 A X π) (w702372 : l ≠ 0)
    (k : ∀ a ∈ w429632 _, π (l • a) = 0) :
    w943462 X π X.Ω (fun _ : Unit => .id) l :=
  ⟨h, X.w457948.sg, ⟨fun _ => w684469, by simp, w702372, fun _ _ q => nsmul_mem q _⟩,
    fun x => ⟨x (), fun _ => rfl⟩, fun _ q => h.ker.1 (q ()), fun a q _ => k a q⟩

theorem w054684.w472529 (h : w054684 A X π) (w702372 : l ≠ 0)
    (k : ∀ a ∈ w429632 _, π (l • a) = 0) {γ : w558530 K}
    (r : γ.1 (ε (1 / 8)) = ε (1 / 8)) (f : ∀ P : w316265 A, (8 * l) • P = 0 → γ • P = P) :
    w895582 ε π (fun _ : Unit => .id) γ := by
  refine ⟨⟨fun P q => f P (by rw [mul_comm, mul_smul, q, smul_zero]), r⟩, 8 * l, by positivity,
    fun N U ⟨d, hd⟩ u => ⟨U, fun _ _ => rfl, fun a q => h.ker.1 ?_⟩⟩
  have : (8 * l) • π a = 0 := by rw [← map_nsmul, mul_comm, mul_smul, k _ q]
  rw [AddMonoidHom.mem_ker, map_sub, ← (u a (by
    rw [map_nsmul, hd, mul_comm, mul_smul, this, smul_zero])).1, f _ this, sub_self]

end w403962.w864268.w552837

end

end

section
open w403962.w393261 w403962.v227629 w403962.w732699
open Matrix Module
noncomputable section
namespace w403962.w864268.w552837

variable {K M : w982096} {A : w667230 K} {e : w456366 →+* ℂ} {ε : ℚ →
    w456366} {g : ℕ} {X : w366926 M e ε (Fin g)}
  {π : w882018 (Fin g) →+ w316265 A} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n']

theorem w905520 {L : AddSubgroup (w882018 n)} (h : L ≤ w429632 n) {m : ℕ}
    (m0 : m ≠ 0)
    (k : ∀ a ∈ w429632 n, m • a ∈ L) : ∃ T l, w015154 L T l ∧
      ∃ i, ∀ a, T.symm (w429469 (m := fun _ : Fin 8 => n) i a) ∈ w429632 _ → a ∈ L := by
  obtain ⟨A, s, a₁, a₂, e⟩ := w705348 m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : w882018 (w550196 n) →ₗ[ℚ] Fin 4 → w882018 n :=
    LinearMap.pi fun i => w129427 (σ (.inl i))
  let q : w882018 (w550196 n) →ₗ[ℚ] Fin 4 → w882018 n :=
    LinearMap.pi fun i => w129427 (σ (.inr i))
  have all : ∀ {P : w882018 n → Prop} {a : w882018 (w550196 n)}, (∀ i, P (p a i)) →
    (∀ i, P (q a i)) →
      ∀ i, P (w129427 i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have w592866 : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨w486571 fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, w126535 a b = w426816 (p a) (p b) + w426816 (q a) (q b) :=
    fun a b => by
    rw [w505582, ← σ.sum_comp, Fintype.sum_sum_type, w954620,
      w954620]
    rfl
  let r := q - w001079 A ∘ₗ p
  let L' : AddSubgroup (w882018 (w550196 n)) :=
    { carrier := {a | (∀ i, p a i ∈ w489908 L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ w489908 L :=
    fun a p b q => w512212 (h p) (h q)
  have low : ∀ a, (∀ i, w129427 i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (w867620 A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • w129427 i a ∈ w429632 n := fun a x =>
    all (P := fun y => m • y ∈ w429632 n) (fun i =>
      w966293 k (x.1 i)) fun i =>
        w966293 k (by
      have := add_mem (le (x.2 i)) (w867620 A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : w101292 (M := ⊥) 1 m L' :=
    ⟨m0, fun a => (w924950 h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := w592866 u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => w358420.2 fun i => map_nsmul (w129427 i) m a ▸ up a x i,
      fun g a a' x y => by
      have := w358420.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i =>
        map_nsmul (w129427 i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : w982096) :=
    { to_finiteDimensional :=
      (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ w456366)) }
  obtain ⟨T, t₁, t₂⟩ := st.w330043
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (w129427 i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    σ (.inr 0), fun a x => ?_⟩
  swap
  · have := ((t₂ _).2 x).2 0
    rw [T.apply_symm_apply] at this
    change w129427 (n := fun _ : Fin 8 => n) _ _ - w001079 A (p _) 0 ∈ L at this
    rwa [show p _ = 0 from funext fun i => (w024948 _ _ _).trans
      (Pi.single_eq_of_ne (σ.injective.ne Sum.inl_ne_inr) _), map_zero, w024948,
        Pi.single_eq_same,
      Pi.zero_apply, sub_zero] at this
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - w001079 A _ i = y (_ - w001079 A _ i)
  rw [map_sub, w535168, w535168, map_sum]
  simp only [map_zsmul]
  rfl

theorem w190194 (q : n ≃ n') (W : Matrix n' n' ℂ) :
    w876888 W (W.submatrix q q) (w517304 q) :=
  ⟨(1 : Matrix n' n' ℂ).submatrix q (Equiv.refl _), fun a =>
    (w564860 q W (w940000 a)).trans (by
    rw [submatrix_mulVec_equiv, one_mulVec]; rfl)⟩

end w403962.w864268.w552837

end

end

end

section

open w403962.w864268 w403962.v227629 w403962.w732699
namespace w403962.w814108

open Matrix Module IntermediateField

variable {K M L : w982096} [NumberField K] [NumberField M] [NumberField L]

theorem w235671 {C : Type} [AddCommGroup C] (w : w558530 K →* AddMonoid.End C)
    {N c : ℕ}
    (hf : {y : C | N • y = 0}.Finite) (hc : {y : C | N • y = 0}.ncard ≤ c)
    (ho : ∃ S : Finset w456366, ∀ γ : w558530 K, (∀ z ∈ S, γ.1 z = z) → ∀ y, N • y = 0 →
      w γ y = y) :
    ∃ (L : w982096) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ c.factorial * finrank ℚ K ∧
      ∀ γ : w558530 K, (∀ z ∈ L, γ.1 z = z) ↔ ∀ y, N • y = 0 → w γ y = y := by
  have : IsAlgClosure ℚ w456366 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ w456366 := IsAlgClosure.isGalois ℚ w456366
  obtain ⟨G, -, h2, h3, h4⟩ := w552837.w051105 w hf hc
  have h1 : w984971 G := ho.imp fun S k γ q => (h4 γ).2 (k γ q)
  have h5 : finrank ℚ (fixedField (G.map (w013927 K))) = G.index * finrank ℚ K := by
    rw [finrank_eq_fixingSubgroup_index, w063664 h1,
      Subgroup.index_map_of_injective _ (w697916 K),
        w107709, ← finrank_eq_fixingSubgroup_index]
  refine ⟨fixedField (G.map (w013927 K)),
    @NumberField.mk _ _ inferInstance (.of_finrank_pos
    (h5 ▸ Nat.mul_pos h2.bot_lt finrank_pos)), fun z hz => (mem_fixedField_iff _ _).2 ?_,
    h5 ▸ Nat.mul_le_mul_right _ h3, fun γ => Iff.trans ?_ (h4 γ)⟩
  · rintro _ ⟨g, -, rfl⟩
    exact g.2 z hz
  refine (IntermediateField.mem_fixingSubgroup_iff _ (w013927 K γ)).symm.trans ?_
  rw [w063664 h1,
    Subgroup.mem_map_iff_mem (w697916 K)]

theorem w512005 {ζ : w456366} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1) :
    ∃ (L : w982096) (_ : NumberField L), K ≤ L ∧ ζ ∈ L ∧ finrank ℚ L ≤ finrank ℚ K * N ∧
      ∀ γ : w558530 K, γ.1 ζ = ζ → ∀ z ∈ L, γ.1 z = z := by
  have hi : IsIntegral ℚ ζ := .of_pow hN.bot_lt (hζ ▸ isIntegral_one)
  have := adjoin.finiteDimensional hi
  refine ⟨K ⊔ ℚ⟮ζ⟯, {}, le_sup_left, (le_sup_right : ℚ⟮ζ⟯ ≤ _) (mem_adjoin_simple_self ℚ ζ),
    (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ?_), fun γ h z hz => ?_⟩
  · rw [adjoin.finrank hi]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℚ ζ (Polynomial.monic_X_pow_sub_C 1 hN)
      (by simp [hζ]))).trans Polynomial.natDegree_X_pow_sub_C.le
  have : K ⊔ ℚ⟮ζ⟯ ≤ ((γ.1 : w456366 →+* w456366).eqLocusField
    (RingHom.id w456366)).toIntermediateField
      fun q => SubfieldClass.ratCast_mem _ q := sup_le γ.2 (adjoin_simple_le_iff.2 h)
  exact this hz

variable {A : w667230 K} {e : w456366 →+* ℂ} {ε : ℚ →
    w456366} {g l : ℕ} {X : w366926 M e ε (Fin g)}
  {π : w882018 (Fin g) →+ w316265 A} {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι]
    {W : Matrix n n ℂ}
  {φ : ι → w882018 n →ₗ[ℚ] w882018 (Fin g)}

theorem w944022 (z : w552837.w943462 X π W φ l) (le : K ≤ L)
    (f : ∀ γ : w558530 L, w552837.w895582 ε π φ (v227629.v243971 le γ)) :
    ∃ Y : w366926 L e ε n, Y.Ω = W ∧ ∀ (γ : w558530 L) (p : ℕ), p.Prime →
      (∀ (N : ℕ) (P : w316265 A), ¬ p ∣ N → N • P = 0 → v227629.v243971 le γ • P = P) → ∀ N,
        ¬ p ∣ N → w913578 Y.Φ γ N := by
  classical
  obtain ⟨c, θ, w457948, law⟩ := z.w451279
  let w : w558530 L →* AddMonoid.End (w316265 A) :=
    (DistribMulAction.toAddMonoidEnd (w558530 K) (w316265 A)).comp (v227629.v243971 le)
  let ρ : ι → w882018 n →+ w316265 A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, w314287, hN⟩ := w123647 a
    obtain ⟨U, -, u⟩ := law _ (f γ) N w314287
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ w429632 n := z.low
  have up : ∀ a ∈ w429632 n, ∀ i, l • ρ i a = 0 :=
    fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := w552837.w576684 w ρ (w429632 n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, w269440⟩ := w137061 (r := 2) l z.iso.ne
  have fx : ∀ γ : w558530 L, (∀ (j : ℕ) (P : w316265 A), 2 ^ j • P = 0 →
    v227629.v243971 le γ • P = P) →
      ∀ j, w913578 Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (w552837.w264317 (j := j) hd ?_ (by
      rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := w269440
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have w691979 : w822855 ε θ Φ := by
    refine w786649 w457948 ⟨fun γ N w314287 => ?_, fun N w314287 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N w314287
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : v892385 n N × ι =>
        w865296 (ρ x.2 (w560311 x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := w559830 w314287 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (v227629.v243971 le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.w774495.w460716.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, w691979, w457948⟩, rfl, fun γ p pp u N nd y hy => ?_⟩
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : w882018 n ⧸ w429632 n) = x • (p ^ s • a : w882018 n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end w403962.w814108

end

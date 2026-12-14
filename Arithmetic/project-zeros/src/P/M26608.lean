module
public import P.M58192
public import P.M69489
public import P.M19347
public import P.M50574
public import P.M45391
public import P.M22129
public import P.M93060
public import P.M21962
public import P.M84813
public import P.M44097
public import P.M77904
public import P.M42479

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w621177
namespace w857564

theorem w799119 {k M N : ℕ} [NeZero k] [NeZero M] (hN : k * M = N) (a : ZMod k) (b : ZMod M) :
    a.val + k * b.val < N := by
  have h1 := ZMod.val_lt a
  have h2 := ZMod.val_lt b
  rw [← hN]
  calc a.val + k * b.val < k + k * b.val := by omega
    _ = k * (b.val + 1) := by ring
    _ ≤ k * M := Nat.mul_le_mul_left _ h2

theorem w421443 {k M N : ℕ} [NeZero k] [NeZero M] (hN : k * M = N) {x x' : ZMod k} {y y' : ZMod M}
    (h : (((x.val + k * y.val : ℕ)) : ZMod N) = (((x'.val + k * y'.val : ℕ)) : ZMod N)) : x = x' ∧ y = y' := by
  have e := congrArg ZMod.val h
  rw [ZMod.val_cast_of_lt (w799119 hN x y), ZMod.val_cast_of_lt (w799119 hN x' y')] at e
  have hx := ZMod.val_lt x
  have hx' := ZMod.val_lt x'
  have hB : 0 < k := Nat.pos_of_ne_zero (NeZero.ne _)
  have hxv : x.val = x'.val := by
    have e2 := congrArg (· % k) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at e2
    exact e2
  have hyv : y.val = y'.val := by
    have e2 := congrArg (· / k) e
    simp only [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hx', zero_add] at e2
    exact e2
  exact ⟨ZMod.val_injective _ hxv, ZMod.val_injective _ hyv⟩

theorem w249209 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {w989692 : ι → ℕ} [∀ i, NeZero (w989692 i)] (D : ∀ i, w131897 → w778835 E.w.D (w989692 i)) (H : ι → w131897 → w778835 E.w.D (E.w430760 r))
    (hr : r ≤ ⌈E.Z ^ 5⌉₊) (hD : ∀ i, E.P ^ r ∣ w989692 i) (hG : G.det = 1)
    (h : w369767 (fun ω => ((fun i => D i ω), (fun i => H i ω)))) : E.w295295 (w073079 E G r D H) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  let ρ : (∀ i, w778835 E.w.D (w989692 i)) →+ (ι → w778835 E.w.D (E.P ^ r)) :=
    { toFun := fun d i j => ZMod.castHom (hD i) (ZMod (E.P ^ r)) (d i j)
      map_zero' := by funext i j; exact (ZMod.castHom (hD i) (ZMod (E.P ^ r))).map_zero
      map_add' := by intro a b; funext i j; exact (ZMod.castHom (hD i) (ZMod (E.P ^ r))).map_add _ _ }
  let w141995 : (ι → w778835 E.w.D (E.P ^ r)) →+ (ι → w778835 E.w.D (E.P ^ r)) :=
    { toFun := fun v i j => ∑ l, G i l • v l j
      map_zero' := by funext i j; simp
      map_add' := by intro a b; funext i j; simp [smul_add, Finset.sum_add_distrib] }
  have hρ : Function.Surjective ρ := fun v =>
    ⟨fun i j => (ZMod.ringHom_surjective (ZMod.castHom (hD i) (ZMod (E.P ^ r))) (v i j)).choose,
      funext fun i => funext fun j =>
        (ZMod.ringHom_surjective (ZMod.castHom (hD i) (ZMod (E.P ^ r))) (v i j)).choose_spec⟩
  have w723505 : Function.Surjective w141995 := by
    intro w
    refine ⟨fun l j => ∑ k, G.adjugate l k • w k j, ?_⟩
    funext i j
    have w313712 : ∀ k, (∑ l, G i l * G.adjugate l k) = (1 : Matrix ι ι ℤ) i k := fun k => by
      rw [← Matrix.mul_apply, Matrix.mul_adjugate, hG, one_smul]
    show ∑ l, G i l • ∑ k, G.adjugate l k • w k j = w i j
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, w313712, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  let f := (w141995.comp ρ).prodMap (AddMonoidHom.id (ι → w778835 E.w.D (E.w430760 r)))
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨u, hu⟩ := w723505 y
    obtain ⟨d, hd⟩ := hρ u
    exact ⟨(d, v), by simp [f, hd, hu]⟩
  have h1 := w357961.w080701.w369767.comp h (w357961.w080701.w904530 f hf)
  let φ : (ι → w778835 E.w.D (E.P ^ r)) × (ι → w778835 E.w.D (E.w430760 r)) → (ι → w778835 E.w.D E.top) :=
    fun p i j => (((p.1 i j).val + E.P ^ r * (p.2 i j).val : ℕ) : ZMod E.top)
  have w096076 : Function.Injective φ := by
    intro p p' hp
    have hh := fun i j => w421443 (w605544.w510005 E hr) (congrFun (congrFun hp i) j)
    exact Prod.ext (funext fun i => funext fun j => (hh i j).1) (funext fun i => funext fun j => (hh i j).2)
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨w096076, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, ← mul_pow, w605544.w510005 E hr]
  have h2 := w357961.w080701.w369767.comp h1 (w357961.w080701.w546029 (Equiv.ofBijective φ hφ))
  show w369767 (fun o i => w073079 E G r D H i o)
  convert h2 using 1
  funext ω i j
  have hres : E.w943211 G r D i ω j = ∑ l, G i l • ZMod.castHom (hD l) (ZMod (E.P ^ r)) (D l ω j) := by
    simp only [w541013.w943211, Finset.sum_apply, Pi.smul_apply, w605544.w007417, ZMod.castHom_apply,
      ZMod.cast_eq_val, Int.cast_natCast]
  simp only [w073079, hres]
  rfl

theorem w196345 (E : w541013 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {w989692 : ι → ℕ}
    [∀ i, NeZero (w989692 i)] (D : ∀ i, w131897 → w778835 E.w.D (w989692 i)) (H : ι → w131897 → w778835 E.w.D (E.w430760 r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (hD : ∀ i, E.P ^ r ∣ w989692 i) (i : ι) : E.v163401 r (w073079 E G r D H i) = E.w943211 G r D i := by
  have h := w969508 E G r D D H hr hD hD i
  have e : w453209 E G (w073079 E G r D H) (fun l => w042137 (D l) (D l)) = w073079 E G r D H := by
    funext i' ω j
    simp [w453209, w042137]
  rwa [e] at h

theorem w892171 (E : w541013 L) {ι : Type} [Fintype ι] (κ : ℕ) (G : Matrix ι ι ℤ) (r : ℕ)
    {q q' w989692 : ι → ℕ} (X : ∀ i, w131897 → w778835 E.w.D (q i)) (W : ∀ i, w131897 → w778835 E.w.D (q' i))
    (D : ∀ i, w131897 → w778835 E.w.D (w989692 i)) (hcard : (Fintype.card ι : ℝ) ≤ E.Z ^ κ)
    (hW : ∀ i, v780494 (fun ω => E.v163401 r (W i) ω ≠ E.w943211 G r X i ω) ≤ E.sc.τ / 16)
    (hD : ∀ i, v780494 (fun ω => E.v163401 r (D i) ω ≠ E.v163401 r (X i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ)) (i : ι) :
    v780494 (fun ω => E.v163401 r (W i) ω ≠ E.w943211 G r D i ω) ≤ E.sc.τ / 8 := by
  have w019127 : (0 : ℝ) < E.Z := by linarith [E.w472339]
  have hτ : 0 ≤ E.sc.τ := by
    have := (w357961.w080701.w063112.w814336 _).trans (hW i)
    linarith
  have hsub : v780494 (fun ω => E.v163401 r (W i) ω ≠ E.w943211 G r D i ω) ≤
      v780494 (fun ω => E.v163401 r (W i) ω ≠ E.w943211 G r X i ω) +
        v780494 (fun ω => ∃ j ∈ (Finset.univ : Finset ι), E.v163401 r (D j) ω ≠ E.v163401 r (X j) ω) := by
    refine w357961.w080701.v724198.w268309 fun ω hB hC hA => hA ?_
    have hB' : E.v163401 r (W i) ω = E.w943211 G r X i ω := not_not.mp hB
    rw [hB']
    unfold w541013.w943211
    refine Finset.sum_congr rfl fun j _ => ?_
    by_contra w713276
    exact hC ⟨j, Finset.mem_univ j, fun h => w713276 (by rw [h])⟩
  have hsum := w883580.w370327 (Finset.univ : Finset ι)
    (fun j ω => E.v163401 r (D j) ω ≠ E.v163401 r (X j) ω)
  have hbound : ∑ j ∈ (Finset.univ : Finset ι), v780494 (fun ω => E.v163401 r (D j) ω ≠ E.v163401 r (X j) ω) ≤
      (Fintype.card ι : ℝ) * (E.sc.τ / (32 * E.Z ^ κ)) := by
    have := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun j _ => hD j
    simpa using this
  have hκ : (0 : ℝ) < E.Z ^ κ := pow_pos w019127 _
  have hc : (Fintype.card ι : ℝ) * (E.sc.τ / (32 * E.Z ^ κ)) ≤ E.sc.τ / 32 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith [hW i]

theorem w225979 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] (x x' y y' : X) :
    w530770 x y ≤ w530770 x' y' + dist x x' * w225675 y + w225675 x' * dist y y' := by
  have h1 := w357961.w903466.w539883.w097848 x x' y 0
  have h2 := w357961.w903466.w539883.w097848 y y' x' 0
  simp only [w357961.w903466.w539883.w087532] at h1 h2
  rw [w357961.w903466.w539883.w044525 y x', w357961.w903466.w539883.w044525 y' x'] at h2
  have e1 : dist y 0 = w225675 y := rfl
  have e2 : dist x' 0 = w225675 x' := rfl
  rw [e1] at h1
  rw [e2, mul_comm] at h2
  linarith

theorem w486429 (E : w541013 L) {ν : Type} [Fintype ν] [DecidableEq ν] {q : ν → ℕ} [∀ i, NeZero (q i)]
    (X : ∀ i, w131897 → w778835 E.w.D (q i)) (h : E.w295295 X) (i : ν) : w369767 (X i) :=
  w357961.w080701.w369767.comp h (f := fun x : (∀ j, w778835 E.w.D (q j)) => x i)
    (w357961.w080701.w904530 (Pi.evalAddMonoidHom (fun j => w778835 E.w.D (q j)) i) (Function.surjective_eval i))

theorem w023475 : ∃ c₀ : ℕ, ∀ E : w541013 L, E.v364617 c₀ →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (G : Matrix ι ι ℤ) (s : w354910 L) (c : ι → w354910 L)
    (w989692 : ι → ℕ) [∀ i, NeZero (w989692 i)] (D D' : ∀ i, w131897 → w778835 E.w.D (w989692 i))
    (H H' : ι → w131897 → w778835 E.w.D (E.w430760 r)), (∀ i, E.w323743 m s (w989692 i)) → (∀ i, E.w323743 m (c i) E.top) →
    G.det = 1 → r ≤ ⌈E.Z ^ 5⌉₊ → (∀ i, E.P ^ r ∣ w989692 i) →
    w369767 (fun ω => ((fun i => D i ω), (fun i => H i ω))) →
    w369767 (fun ω => ((fun i => D' i ω), (fun i => H' i ω))) →
    w530770 (E.S.v040221 (E.w158919 (fun _ => s) w989692 D)) (E.S.v040221 (E.w158919 c (fun _ => E.top) (w073079 E G r D H))) =
      w530770 (E.S.v040221 (E.w158919 (fun _ => s) w989692 D')) (E.S.v040221 (E.w158919 c (fun _ => E.top) (w073079 E G r D' H'))) := by
  refine ⟨0, fun E _ ι _ _ m r G s c w989692 _ D D' H H' hFs hFc w557112 hr w157548 hU hU' => ?_⟩
  obtain ⟨g, hg⟩ := w357961.w080701.w369767.conj hU hU'
  have hD' : D' = fun i => w205776 g (D i) := by
    funext i ω
    exact (congrArg (fun p => p.1 i) (congrFun hg ω)).symm
  have w837062 : H' = fun i => w205776 g (H i) := by
    funext i ω
    exact (congrArg (fun p => p.2 i) (congrFun hg ω)).symm
  subst hD' w837062
  have w227209 : E.w295295 D := w357961.w080701.w369767.v206528 hU
  have w451196 : E.w295295 (w073079 E G r D H) := w249209 E G r D H hr w157548 w557112 hU
  have w050328 : ∀ {a : w354910 L} {q : ℕ}, E.w323743 m a q → w733139 E.w E.sc E.w229224 E.B m a := fun h =>
    ⟨h.1, h.2.1, E.g, E.w654594, E.w989337, h.2.2.2.1⟩
  have hs : ∀ i, E.ℛ.w293067 s (w989692 i) (w205776 g (D i)) = g • E.ℛ.w293067 s (w989692 i) (D i) := fun i =>
    ((E.ℛ.eqv (w050328 (hFs i)) (hFs i).2.2.2.2) g (D i) (w486429 E D w227209 i)).symm
  have hc : ∀ i, E.ℛ.w293067 (c i) E.top (w205776 g (w073079 E G r D H i)) = g • E.ℛ.w293067 (c i) E.top (w073079 E G r D H i) :=
    fun i => ((E.ℛ.eqv (w050328 (hFc i)) (hFc i).2.2.2.2) g (w073079 E G r D H i)
      (w486429 E (w073079 E G r D H) w451196 i)).symm
  have hl : w073079 E G r (fun i => w205776 g (D i)) (fun i => w205776 g (H i)) = fun i => w205776 g (w073079 E G r D H i) := rfl
  have e1 : E.w158919 (fun _ => s) w989692 (fun i => w205776 g (D i)) = g • E.w158919 (fun _ => s) w989692 D := by
    unfold w541013.w158919
    rw [w357961.w080701.w093033]
    exact congrArg _ (funext hs)
  have e2 : E.w158919 c (fun _ => E.top) (fun i => w205776 g (w073079 E G r D H i)) =
      g • E.w158919 c (fun _ => E.top) (w073079 E G r D H) := by
    unfold w541013.w158919
    rw [w357961.w080701.w093033]
    exact congrArg _ (funext hc)
  rw [hl, e1, e2, w920300.w379801.w136935 E.S, w920300.w379801.w136935 E.S, w357961.w080701.w446982]

theorem w605811 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → w354910 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.w323743 m (a i) (q i)) →
      E.w295295 X → w225675 (E.S.v040221 (E.w158919 a q X)) ≤ E.Z ^ (κ + 1) := by
  intro κ
  obtain ⟨c, h⟩ := w696611 (L := L) κ
  refine ⟨c, fun E hE ν _ _ m a q _ X hcard hF hX => ?_⟩
  rw [(E.S.res.w194888 _).2]
  exact h E hE m a q X hcard hF (w486429 E X hX)

theorem w719132 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (q w989692 : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (w989692 i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)) (D₀ : ∀ i, w131897 → w778835 E.w.D (w989692 i)) (H₀ : ι → w131897 → w778835 E.w.D (E.w430760 r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.P ^ r * E.Υ ^ 2 ≤ q i) →
      (∀ i, E.P ^ r ∣ w989692 i) → E.w295295 X → w369767 (fun ω => ((fun i => D₀ i ω), (fun i => H₀ i ω))) →
      ∃ (D : ∀ i, w131897 → w778835 E.w.D (w989692 i)) (H : ι → w131897 → w778835 E.w.D (E.w430760 r)),
        w369767 (fun ω => ((fun i => D i ω), (fun i => H i ω))) ∧
        ∀ i, v780494 (fun ω => E.v163401 r (D i) ω ≠ E.v163401 r (X i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ) := by
  intro κ
  obtain ⟨c₁, hF⟩ := w945056 (L := L) κ
  obtain ⟨c₂, hS⟩ := v632250 (L := L)
  refine ⟨max c₁ c₂, fun E hE ι _ _ r q w989692 _ _ X D₀ H₀ hcard hr hq w157548 hX _ => ?_⟩
  obtain ⟨w136728, -, -, w506308, w763468, -⟩ := hF E (hE.mono (le_max_left _ _)) r q q X X hcard hr hq hX hX
  have w361782 := hS E (hE.mono (le_max_right _ _)) 0 r (by rw [Nat.cast_zero]; linarith [E.w472339]) hr
  have w469865 : E.P ^ r ∣ w973883 E 2 := w361782.2.2.2.1
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hB : 0 < E.P ^ r := Nat.pos_of_ne_zero (NeZero.ne _)
  have hM : ∀ i, NeZero (w989692 i / E.P ^ r) := fun i =>
    ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (w157548 i)) hB).ne'⟩
  have hN : ∀ i, E.P ^ r * (w989692 i / E.P ^ r) = w989692 i := fun i => Nat.mul_div_cancel' (w157548 i)
  obtain ⟨W, hW, w418712⟩ := w920300.v476373.w161858 (fun i => w136728 i)
    (fun i => (w486429 E w136728 w506308 i).1)
    ((∀ i, w778835 E.w.D (w989692 i / E.P ^ r)) × (ι → w778835 E.w.D (E.w430760 r)))
  have hP : w369767 (v908891 (fun o i => w136728 i o) W) := w357961.w080701.w250976.mpr ⟨w506308, hW, w418712⟩
  let ρ : (ι → w778835 E.w.D (w973883 E 2)) →+ (ι → w778835 E.w.D (E.P ^ r)) :=
    { toFun := fun d i j => ZMod.castHom w469865 (ZMod (E.P ^ r)) (d i j)
      map_zero' := by funext i j; exact (ZMod.castHom w469865 (ZMod (E.P ^ r))).map_zero
      map_add' := by intro a b; funext i j; exact (ZMod.castHom w469865 (ZMod (E.P ^ r))).map_add _ _ }
  have hρ : Function.Surjective ρ := fun v =>
    ⟨fun i j => (ZMod.ringHom_surjective (ZMod.castHom w469865 (ZMod (E.P ^ r))) (v i j)).choose,
      funext fun i => funext fun j =>
        (ZMod.ringHom_surjective (ZMod.castHom w469865 (ZMod (E.P ^ r))) (v i j)).choose_spec⟩
  let f := ρ.prodMap (AddMonoidHom.id ((∀ i, w778835 E.w.D (w989692 i / E.P ^ r)) × (ι → w778835 E.w.D (E.w430760 r))))
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨d, hd⟩ := hρ y
    exact ⟨(d, v), by simp [f, hd]⟩
  have h1 := w357961.w080701.w369767.comp hP (w357961.w080701.w904530 f hf)
  let φ : (ι → w778835 E.w.D (E.P ^ r)) × ((∀ i, w778835 E.w.D (w989692 i / E.P ^ r)) × (ι → w778835 E.w.D (E.w430760 r))) →
      (∀ i, w778835 E.w.D (w989692 i)) × (ι → w778835 E.w.D (E.w430760 r)) :=
    fun p => (fun i j => (((p.1 i j).val + E.P ^ r * (p.2.1 i j).val : ℕ) : ZMod (w989692 i)), p.2.2)
  have w096076 : Function.Injective φ := by
    rintro ⟨a, v, h⟩ ⟨a', v', h'⟩ hp
    have hh := fun i j => w421443 (hN i) (congrFun (congrFun (congrArg Prod.fst hp) i) j)
    have h2' : h = h' := congrArg Prod.snd hp
    simp only [Prod.mk.injEq]
    exact ⟨funext fun i => funext fun j => (hh i j).1, funext fun i => funext fun j => (hh i j).2, h2'⟩
  have key : (∏ i, w989692 i ^ Fintype.card E.w.D) =
      ((E.P ^ r) ^ Fintype.card E.w.D) ^ Fintype.card ι * ∏ i, (w989692 i / E.P ^ r) ^ Fintype.card E.w.D := by
    rw [← Finset.card_univ (α := ι), ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← mul_pow, hN i]
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨w096076, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
    rw [key]
    ring
  have h2 := w357961.w080701.w369767.comp h1 (w357961.w080701.w546029 (Equiv.ofBijective φ hφ))
  refine ⟨fun i ω => (φ (f ((fun i => w136728 i ω), W ω))).1 i, fun i ω => (W ω).2 i, h2, fun i => ?_⟩
  have hres : ∀ ω, E.v163401 r (fun ω => (φ (f ((fun i => w136728 i ω), W ω))).1 i) ω = E.v163401 r (w136728 i) ω := by
    intro ω
    funext j
    rw [w605544.w007417, w605544.w007417]
    have hlt := w799119 (hN i) (ZMod.castHom w469865 (ZMod (E.P ^ r)) (w136728 i ω j)) ((W ω).1 i j)
    show ((((((ZMod.castHom w469865 (ZMod (E.P ^ r)) (w136728 i ω j)).val + E.P ^ r * ((W ω).1 i j).val : ℕ) :
      ZMod (w989692 i)).val : ℕ) : ℤ) : ZMod (E.P ^ r)) = _
    rw [ZMod.val_cast_of_lt hlt, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val, ZMod.castHom_apply, ZMod.cast_eq_val]
  calc v780494 (fun ω => E.v163401 r (fun ω => (φ (f ((fun i => w136728 i ω), W ω))).1 i) ω ≠ E.v163401 r (X i) ω)
      = v780494 (fun ω => E.v163401 r (w136728 i) ω ≠ E.v163401 r (X i) ω) := by
        congr 1
        funext ω
        rw [hres ω]
    _ ≤ _ := w763468 i

theorem w602048 (E : w541013 L) {m r q : ℕ} (h : E.v886155 m r q) : E.v886155 m r E.top := by
  obtain ⟨h1, h2, h3⟩ := h
  have w053036 : 1 ≤ E.Υ := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero)
  have hq : q ≤ E.top := by
    rcases h3 with h3 | h3
    · exact le_trans (Nat.le_mul_of_pos_right q w053036) h3
    · exact h3.le
  refine ⟨le_trans h1 (by exact_mod_cast hq), le_trans h2 hq, Or.inr rfl⟩

end w857564
end w621177

end w920300.w541013

end

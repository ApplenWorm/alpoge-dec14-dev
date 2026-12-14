module

public import P.M09482
public import P.M29121

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w920300.w687423.w500415
open w357961 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c)

def w810407 : ℕ := ∑ k ∈ Finset.range G.n, (G.q₀ : ℕ) ^ ((2 * G.e - 1) * k)

def w246276 : ℕ := 2 * G.e * G.n - G.n

theorem w804391 : G.n ≤ 2 * G.e * G.n := by
  have := G.w473216
  nlinarith

theorem w726715 (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) :
    G.v641011 = (((G.q₀ : ℕ) ^ G.n * w810407 G : ℕ) : 𝓞 L) := by
  unfold w865716.v641011 w865716.v911147 w810407
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  simp only [hπ, Finset.prod_const, Nat.card_Ico]
  rw [← pow_mul, ← pow_add, ← pow_add]
  congr 1
  have h1 : (2 * G.e - 1) * k = 2 * G.e * k - k := by rw [Nat.sub_mul, one_mul]
  have h2 : k ≤ 2 * G.e * k := by have := G.w473216; nlinarith
  rw [h1]
  generalize 2 * G.e * k = A at *
  omega

theorem w747030 (hn : 0 < G.n) : Nat.Coprime (w810407 G) (G.q₀ : ℕ) := by
  unfold w810407
  obtain ⟨n', hn'⟩ : ∃ n', G.n = n' + 1 := ⟨G.n - 1, by omega⟩
  rw [hn', Finset.sum_range_succ', mul_zero, pow_zero]
  have hd : ∀ k ∈ Finset.range n', (G.q₀ : ℕ) ∣ (G.q₀ : ℕ) ^ ((2 * G.e - 1) * (k + 1)) := fun k _ => by
    have : 1 ≤ (2 * G.e - 1) * (k + 1) := by
      have := G.w473216
      exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    exact dvd_pow_self _ (by omega)
  obtain ⟨Y, hY⟩ := Finset.dvd_sum hd
  rw [hY, add_comm, Nat.coprime_add_mul_left_left]
  exact Nat.coprime_one_left _

theorem w650580 : G.S = (G.q₀ : ℕ) ^ G.n * (G.q₀ : ℕ) ^ w246276 G := by
  unfold w865716.S w246276
  rw [← pow_add]
  congr 1
  have := w804391 G
  omega

theorem w732549 : G.M 0 = (G.q₀ : ℕ) ^ G.n * ((G.q₀ : ℕ) ^ w246276 G * G.B₀) := by
  unfold w865716.M
  rw [Nat.sub_zero, ← mul_assoc, ← pow_add]
  congr 2
  have := w804391 G
  unfold w246276
  omega

theorem w246744 {M' : ℕ} (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') : M' = (G.q₀ : ℕ) ^ w246276 G * G.B₀ := by
  have h := (w732549 G).symm.trans hM
  exact (Nat.eq_of_mul_eq_mul_left (pow_pos G.q₀.2.pos _) h).symm

def w967907 (x : ∀ k : ℕ, w778835 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) (d : D) : ℕ :=
  ∑ k ∈ Finset.range G.n, G.s ^ k * (x k d).val

theorem w704788 (ω : w131897) (d : D) :
    b.repr (w083008.lam G ω) d = (w967907 G (fun k => G.X k ω) d : ℤ) := by
  unfold w083008.lam w967907
  rw [map_sum, Nat.cast_sum]
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (G.s : 𝓞 L) ^ k * w136914 b (G.X k ω) = ((G.s ^ k : ℕ) : ℤ) • w136914 b (G.X k ω) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul, w577046]
  push_cast
  ring

theorem v545724 (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (j : ℕ) (ω : w131897) (d : D) :
    w083008.top G j ω d = ((w967907 G (fun k => G.X k ω) d + (G.q₀ : ℕ) ^ G.n * w810407 G * (G.w007812 j ω d).val +
      G.S * (G.w065886 j ω d).val : ℕ) : ZMod (G.M 0)) := by
  unfold w083008.top w909024
  rw [w726715 G hπ]
  have e1 : (((G.q₀ : ℕ) ^ G.n * w810407 G : ℕ) : 𝓞 L) * w136914 b (G.w007812 j ω) =
      (((G.q₀ : ℕ) ^ G.n * w810407 G : ℕ) : ℤ) • w136914 b (G.w007812 j ω) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  have e2 : (G.S : 𝓞 L) * w136914 b (G.w065886 j ω) = ((G.S : ℕ) : ℤ) • w136914 b (G.w065886 j ω) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [e1, e2, map_add, map_add, map_zsmul, map_zsmul]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, w577046, w704788]
  push_cast
  ring

def w164545 (x : ∀ k : ℕ, w778835 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) :
    w778835 D ((G.q₀ : ℕ) ^ G.n) :=
  fun d => (w967907 G x d : ZMod ((G.q₀ : ℕ) ^ G.n))

def w591178 (M' : ℕ) (x : ∀ k : ℕ, w778835 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) : w778835 D M' :=
  fun d => ((w967907 G x d / (G.q₀ : ℕ) ^ G.n : ℕ) : ZMod M')

def w811915 (M' : ℕ) (r : w778835 D G.w005243) (z : w778835 D G.B₀) : w778835 D M' :=
  fun d => ((w810407 G * (r d).val + (G.q₀ : ℕ) ^ w246276 G * (z d).val : ℕ) : ZMod M')

theorem w125922 (Q B x w : ℕ) :
    (((x % Q + Q * (w % B)) : ℕ) : ZMod (Q * B)) = ((x % Q + Q * w : ℕ) : ZMod (Q * B)) := by
  have hw := Nat.mod_add_div w B
  conv_rhs => rw [← hw]
  push_cast
  rw [show (Q : ZMod (Q * B)) * ((w % B : ℕ) + (B : ZMod (Q * B)) * ((w / B : ℕ) : ZMod (Q * B))) =
      (Q : ZMod (Q * B)) * ((w % B : ℕ) : ZMod (Q * B)) + ((Q * B : ℕ) : ZMod (Q * B)) * ((w / B : ℕ) : ZMod (Q * B)) by
    push_cast; ring, ZMod.natCast_self, zero_mul, add_zero]

theorem w585560 (hn : 0 < G.n) {M' : ℕ} [NeZero M'] (hM' : (G.q₀ : ℕ) ^ w246276 G * G.B₀ = M')
    {R : w131897 → w778835 D G.w005243} {Z : w131897 → w778835 D G.B₀} (h : w369767 (v908891 R Z)) :
    w369767 (fun ω => w811915 G M' (R ω) (Z ω)) := by
  classical
  obtain ⟨hR, w512847, w751257⟩ := w250976.mp h
  haveI : NeZero ((G.q₀ : ℕ) ^ w246276 G) := ⟨pow_ne_zero _ G.q₀.2.ne_zero⟩
  set Q := (G.q₀ : ℕ) ^ w246276 G with hQ
  have w800729 := Indep.w381272 w512847 w751257.symm fun r : w778835 D G.w005243 =>
    Equiv.addRight (fun d => ((w810407 G * (r d).val / Q : ℕ) : ZMod G.B₀))
  have hdvd : Q ∣ G.w005243 := by
    unfold w865716.w005243
    exact Dvd.dvd.mul_right (pow_dvd_pow _ (by unfold w246276; omega)) _
  have hcop : Nat.Coprime (w810407 G) Q := (w747030 G hn).pow_right _
  let u : (ZMod Q)ˣ := ZMod.unitOfCoprime (w810407 G) hcop
  let φ : w778835 D G.w005243 →+ w778835 D Q :=
    { toFun := fun r d => (w810407 G : ZMod Q) * ZMod.castHom hdvd (ZMod Q) (r d)
      map_zero' := by funext d; simp
      map_add' := fun r r' => by funext d; simp only [Pi.add_apply, map_add, mul_add] }
  have w398641 : Function.Surjective φ := by
    intro y
    have hs : Function.Surjective (ZMod.castHom hdvd (ZMod Q)) := ZMod.ringHom_surjective _
    refine ⟨fun d => (hs ((u⁻¹ : (ZMod Q)ˣ) * y d)).choose, funext fun d => ?_⟩
    show (w810407 G : ZMod Q) * ZMod.castHom hdvd (ZMod Q) (hs ((u⁻¹ : (ZMod Q)ˣ) * y d)).choose = y d
    rw [(hs _).choose_spec, ← mul_assoc]
    have hu : (u : ZMod Q) = (w810407 G : ZMod Q) := ZMod.coe_unitOfCoprime _ _
    rw [← hu, Units.mul_inv, one_mul]
  have hlo : w369767 (fun ω => φ (R ω)) := hR.comp (w904530 φ w398641)
  have hind : Indep (fun ω => φ (R ω)) (fun ω => Equiv.addRight
      (fun d => ((w810407 G * (R ω d).val / Q : ℕ) : ZMod G.B₀)) (Z ω)) :=
    w800729.2.symm.mono (fun ω ω' e => congrArg φ e) (w063112.w656511 _)
  have w286148 := w250976.mpr ⟨hlo, w800729.1, hind⟩
  have hu := w063112.w523873 w286148 (w215969.w242101 Q G.B₀ M' hM')
  have heq : (fun ω => w811915 G M' (R ω) (Z ω)) = fun ω => w215969.w242101 Q G.B₀ M' hM'
      (φ (R ω), Equiv.addRight (fun d => ((w810407 G * (R ω d).val / Q : ℕ) : ZMod G.B₀)) (Z ω)) := by
    funext ω
    funext d
    rw [w215969.w832339]
    dsimp only
    have h1 : φ (R ω) d = ((w810407 G * (R ω d).val : ℕ) : ZMod Q) := by
      show (w810407 G : ZMod Q) * ZMod.castHom hdvd (ZMod Q) (R ω d) = _
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      push_cast
      ring
    have h2 : (Equiv.addRight (fun d => ((w810407 G * (R ω d).val / Q : ℕ) : ZMod G.B₀)) (Z ω)) d =
        (((Z ω d).val + w810407 G * (R ω d).val / Q : ℕ) : ZMod G.B₀) := by
      simp only [Equiv.coe_addRight, Pi.add_apply]
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [h1, h2, ZMod.val_natCast, ZMod.val_natCast]
    unfold w811915
    subst hM'
    rw [w125922]
    simp only [← hQ]
    congr 1
    have h := Nat.mod_add_div (w810407 G * (R ω d).val) Q
    zify at h ⊢
    linear_combination -h
  rw [heq]
  exact hu

theorem w931626 (k : ℕ) (hk : k < G.n) : (G.q₀ : ℕ) ^ G.n ∣ G.s ^ k * G.w990750 k := by
  unfold w865716.s w865716.w990750
  rw [← pow_mul, ← mul_assoc, ← pow_add]
  apply Dvd.dvd.mul_right
  apply pow_dvd_pow
  have he := G.w473216
  have h1 : 2 * G.e * k + 2 * G.e * (G.n - k - 1) = 2 * G.e * (G.n - 1) := by
    rw [← mul_add]
    congr 1
    omega
  have h3 : 2 * (G.n - 1) ≤ 2 * G.e * (G.n - 1) := by nlinarith
  generalize 2 * G.e * k = A at h1 ⊢
  generalize 2 * G.e * (G.n - k - 1) = B at h1 ⊢
  generalize 2 * G.e * (G.n - 1) = C at h1 h3
  omega

def w162387 (x : ∀ k : Fin G.n, w778835 D (G.w990750 k)) (d : D) : ℕ := ∑ k : Fin G.n, G.s ^ (k : ℕ) * (x k d).val

def w034931 : (∀ k : Fin G.n, w778835 D (G.w990750 k)) →+
    w778835 D ((G.q₀ : ℕ) ^ G.n) × (∀ k : {k : Fin G.n // 1 ≤ k.1}, w778835 D (G.w990750 k.1)) where
  toFun x := (fun d => (w162387 G x d : ZMod ((G.q₀ : ℕ) ^ G.n)), fun k => x k.1)
  map_zero' := by
    refine Prod.ext (funext fun d => ?_) rfl
    simp [w162387]
  map_add' x y := by
    refine Prod.ext (funext fun d => ?_) rfl
    simp only [w162387, Pi.add_apply, Prod.fst_add]
    rw [← Nat.cast_add, ← Finset.sum_add_distrib, Nat.cast_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ZMod.val_add]
    have hz : ((G.s ^ (k : ℕ) * G.w990750 k : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (w931626 G k k.2)
    have w586911 : ((G.s ^ (k : ℕ) * (((x k d).val + (y k d).val) % G.w990750 k) +
        G.s ^ (k : ℕ) * G.w990750 k * (((x k d).val + (y k d).val) / G.w990750 k) : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) =
        ((G.s ^ (k : ℕ) * (((x k d).val + (y k d).val) % G.w990750 k) : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) := by
      rw [Nat.cast_add, Nat.cast_mul (G.s ^ (k : ℕ) * G.w990750 k), hz, zero_mul, add_zero]
    have w651658 : G.s ^ (k : ℕ) * (((x k d).val + (y k d).val) % G.w990750 k) +
        G.s ^ (k : ℕ) * G.w990750 k * (((x k d).val + (y k d).val) / G.w990750 k) =
        G.s ^ (k : ℕ) * (x k d).val + G.s ^ (k : ℕ) * (y k d).val := by
      rw [mul_assoc, ← mul_add, Nat.mod_add_div, mul_add]
    rw [← w586911, w651658, Nat.cast_add]

theorem w744121 (hn : 0 < G.n) : Function.Surjective (w034931 G) := by
  classical
  haveI : NeZero ((G.q₀ : ℕ) ^ G.n) := ⟨pow_ne_zero _ G.q₀.2.ne_zero⟩
  rintro ⟨e, w804753⟩
  let i0 : Fin G.n := ⟨0, hn⟩
  let w433116 : w778835 D ((G.q₀ : ℕ) ^ G.n) := fun d => ∑ k ∈ Finset.univ.erase i0,
    (if h : 1 ≤ k.1 then ((G.s ^ (k : ℕ) * (w804753 ⟨k, h⟩ d).val : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) else 0)
  let x : ∀ k : Fin G.n, w778835 D (G.w990750 k) := fun k =>
    if h : 1 ≤ k.1 then w804753 ⟨k, h⟩ else fun d => (((e d - w433116 d).val : ℕ) : ZMod (G.w990750 k))
  refine ⟨x, Prod.ext (funext fun d => ?_) (funext fun w219224 => ?_)⟩
  · show ((w162387 G x d : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) = e d
    unfold w162387
    rw [Nat.cast_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have h0 : ((G.s ^ (i0 : ℕ) * (x i0 d).val : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) = e d - w433116 d := by
      have hx0 : x i0 = fun d => (((e d - w433116 d).val : ℕ) : ZMod (G.w990750 i0)) := dif_neg (by simp [i0])
      rw [hx0]
      have hlt : (e d - w433116 d).val < G.w990750 i0 := lt_of_lt_of_le (ZMod.val_lt _)
        (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (by simpa [i0] using w931626 G 0 hn))
      simp only [i0, pow_zero, one_mul]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val]
    have hr : ∑ k ∈ Finset.univ.erase i0, ((G.s ^ (k : ℕ) * (x k d).val : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) =
        w433116 d := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have w510383 : 1 ≤ k.1 := by
        have w713276 : k ≠ i0 := Finset.ne_of_mem_erase hk
        by_contra h
        apply w713276
        ext
        simp only [i0]
        omega
      simp only [x, dif_pos w510383]
    rw [h0, hr, sub_add_cancel]
  · show x w219224.1 = w804753 w219224
    simp only [x, dif_pos w219224.2]

theorem w259584 (ω : w131897) (d : D) : w967907 G (fun k => G.X k ω) d = w162387 G (fun k => G.X k ω) d :=
  (Fin.sum_univ_eq_sum_range (fun k => G.s ^ k * (G.X k ω d).val) G.n).symm

end w920300.w687423.w500415

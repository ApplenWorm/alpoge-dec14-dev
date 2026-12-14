module

public import P.M22798
public import P.M71056
public import P.M31614
public import P.M78862
public import P.M87564
public import P.M42796
public import P.M72875
public import P.M10057

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w647649
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section w189111
open w357961.w560388
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w357961.w560388.w911996 D) {n : ℕ}

theorem w943968 {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, w849085 n (a α)) {ϱ : ℝ≥0} (h1 : ∀ α, ∀ μ ∈ v383305 p, a α 0 μ ≤ ϱ) (u : σ → (ZMod (p ^ n))ˣ)
    {Δ : Type} {Z : w131897 → Δ} (κ : σ → Δ → ZMod (p ^ n)) {E : w131897 → σ → ZMod (p ^ n)} (hE : w369767 E)
    (hi : Indep E Z) :
    Cone.v896483 S n a (fun ω α => (u α : ZMod (p ^ n)) * E ω α + κ α (Z ω)) ⊞₂ ϱ • w851296 W Z =
      Cone.v896483 S n a E ⊞₂ ϱ • w851296 W Z := by
  classical
  obtain ⟨w745764, hi'⟩ := hi.w381272 hE fun _ => Equiv.piCongrRight fun α => Units.mulLeft (u α)
  have key := w548543 (Cone.w339247 S ha).eqv (Cone.w717079 S ha h1) w745764 hi' fun d α => κ α d
  have w721131 : ∀ α, w369767 fun ω => E ω α := fun α =>
    hE.comp (w904530 (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α) fun y => ⟨fun _ => y, rfl⟩)
  have w266278 : Cone.v896483 S n a (fun ω => (Equiv.piCongrRight fun α => Units.mulLeft (u α)) (E ω)) =
      Cone.v896483 S n a E :=
    w660159 fun α _ => Cone.w865065 S (ha α) (u α) (w721131 α)
  rw [w266278] at key
  exact key

end w189111

theorem w123270 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) (n : ℕ) {ν : Type} [Fintype ν]
    [DecidableEq ν] {q : ν → ℕ} [∀ α, NeZero (q α)] (w158248 : ∀ α, (P : ℕ) ^ n ≤ q α)
    {X : ∀ α, w131897 → w778835 w.D (q α)} (hX : w369767 fun o α => X α o) {Δ : Type} [Fintype Δ] {Z : w131897 → Δ}
    (w512847 : Loc Z) (hXZ : Indep (fun o α => X α o) Z) {ε₀ : ℝ}
    (hε₀ : ∀ α, (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q α ≤ ε₀) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n),
      w.w356504 P n ε₀ E (fun α => w.w623945 1 (X α)) ∧ Indep (fun t i => E i t) Z := by
  classical
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n with hm
  obtain ⟨F, w398590, w133356, w418712, hpr⟩ := w689256 (σ := ν) (m := m) (fun _ => w.v072991 1)
    (q := q) (X := X) hX w512847 hXZ w158248
  let e2 : ((α : ν) → w778835 w.D m × (w.D → Fin (q α / m))) ≃
      (ν → w778835 w.D m) × ((α : ν) → (w.D → Fin (q α / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have w392273 := w357961.w080701.w063112.w523873 w133356 e2
  have hF : w369767 fun o (u : ν) => F u o :=
    w357961.w080701.w063112.w812984 (E' := fun o (u : ν) => w398590 u o) w392273
  let w528699 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.w834790 P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (w099053 (w.v072991 1) w528699) := w.w448164 hP n
  refine ⟨fun i o => w099053 (w.v072991 1) w528699 (F i.1 o) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert w323099 (w.v072991 1) w528699 hb hF
  · have hrd : ∀ a, w.w293067 P n a = w.w834790 P hP n a := fun a => by rw [w178017.w293067, dif_pos hP]; rfl
    have hg : ∀ a : 𝓞 L, w.w293067 P n (τ' • a) = w528699 τ' a := fun a => by rw [hrd]; rfl
    have key : ∀ o, w136914 (w.v072991 1) (X α o) =
        w136914 (w.v072991 1) (F α o) + (m : ℤ) • ∑ j, ((w398590 α o j : ℕ) : ℤ) • w.v072991 1 j →
        w099053 (w.v072991 1) w528699 (F α o) τ' = w.w293067 P n (τ' • w.w623945 1 (X α) o) := by
      intro o ho
      rw [hg, w178017.w623945, ho, map_add, map_zsmul, w108667]
      simp only [w099053, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    calc v780494 (fun o => w099053 (w.v072991 1) w528699 (F α o) τ' ≠ w.w293067 P n (τ' • w.w623945 1 (X α) o))
        ≤ v780494 (fun o => w136914 (w.v072991 1) (X α o) ≠
            w136914 (w.v072991 1) (F α o) + (m : ℤ) • ∑ j, ((w398590 α o j : ℕ) : ℤ) • w.v072991 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ (Fintype.card w.D : ℝ) * (m : ℝ) / q α := hpr α
      _ ≤ ε₀ := hε₀ α
  · refine Indep.mono w418712 (fun ω ω' h => ?_) (w357961.w080701.w063112.w656511 Z)
    have hF' : (fun α => F α ω) = fun α => F α ω' := congrArg (fun p => p.2.1) h
    funext i
    simp only [congrFun hF' i.1]

theorem w251965 (w : w178017 L) {P : Nat.Primes} (hSp : P ∈ w.w467740) (h7 : 7 ≤ (P : ℕ)) (n : ℕ)
    [NeZero ((P : ℕ) ^ n)] {ν : Type} [Fintype ν] [DecidableEq ν] {A : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : ∀ i, w849085 n (A i)) {ϱ : ℝ≥0} (h1 : ∀ i μ, A i 0 μ ≤ ϱ) {V V' : ν → w131897 → 𝓞 L} {Δ : Type}
    [Fintype Δ] {Z : w131897 → Δ} (w512847 : Loc Z) (ε : ν → 𝓞 L) (hfix : ∀ α (σ : L ≃ₐ[ℚ] L), σ • ε α = ε α)
    (u : ν → (ZMod ((P : ℕ) ^ n))ˣ) (hu : ∀ α, (u α : ZMod ((P : ℕ) ^ n)) = w.w293067 P n (ε α))
    (w568087 : ν → Δ → 𝓞 L) {τ₀ τ₁ : ℝ} (E₀ : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n))
    (w636585 : w.w356504 P n τ₀ E₀ V) (w478534 : Indep (fun t i => E₀ i t) Z)
    (hV : ∀ α, v780494 (fun o => V' α o ≠ ε α * V α o + w568087 α (Z o)) ≤ τ₁) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n), w.w356504 P n (τ₀ + τ₁) E V' ∧
      (w381257 Finset.univ fun i => w.v886128.v439092 P n (A i) (E i)) ⊞₂ ϱ • w851296 (w.A.res P) Z =
        (w381257 Finset.univ fun i => w.v886128.v439092 P n (A i) (E₀ i)) ⊞₂ ϱ • w851296 (w.A.res P) Z := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨w904687, w736808⟩ := w636585
  set κ' : ν × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n) := fun i c => w.w293067 P n (i.2 • w568087 i.1 c) with hκ'
  set U : ν × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ := fun i => u i.1 with hU
  set E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n) :=
    fun i o => (U i : ZMod ((P : ℕ) ^ n)) * E₀ i o + κ' i (Z o) with hE
  have hs₁ := Indep.w381272 w904687 w478534 fun _ => Equiv.piCongrRight fun i => Units.mulLeft (U i)
  have hs₂ := Indep.w381272 hs₁.1 hs₁.2 fun c => Equiv.addRight fun i => κ' i c
  have w504623 : w369767 (fun o i => E i o) := hs₂.1
  refine ⟨E, ⟨w504623, fun α σ => ?_⟩, ?_⟩
  · have hb := w357961.w080701.w181844.w268309 (w736808 α σ) (hV α) (A := fun o =>
      E (α, σ) o ≠ w.w293067 P n (σ • V' α o)) (fun o h₁ h₂ => by
        simp only [not_not, ne_eq] at h₁ h₂ ⊢
        rw [h₂, smul_add, smul_mul', hfix, map_add, w.w305434 hSp, ← hu, ← h₁]
        try rfl)
    linarith
  · have key := w943968 (w.sys P h7) hs (fun i μ _ => h1 i μ) U κ' w904687 w478534
    have w415429 := congrArg (w.core P).v133105 key
    erw [(w.core P).w046540, (w.core P).w046540, (w.core P).w460046,
      (w.core P).w740514 w512847] at w415429
    simp only [Cone.v896483, w883580.w544622] at w415429
    simp only [w883580.w178017.v439092, dif_pos h7]
    exact w415429

theorem w949957 (w : w178017 L) {sc : w816080} {c : ℕ} {B : ℝ} (hc : 1 ≤ c) {m q : ℕ} {a : w354910 L}
    (ha : w733139 w sc c B m a) (hq : w668408 w sc m q) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    (Fintype.card w.D : ℝ) * ((P : ℕ) ^ m : ℕ) / q ≤ 7 / 8 * sc.τ ∧ (P : ℕ) ^ m ≤ q := by
  obtain ⟨-, -, g, ⟨⟨⟨-, w665466⟩, hW⟩, -, -, w916902⟩, -, -⟩ := ha
  obtain ⟨-, -, w874779, w691213, -⟩ := hW
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have hT := sc.w487912
  have hτ := sc.w282656
  have hc1 : 1 ≤ w.w809109 := w110546.trans hdc
  have w147230 : w.w809109 ^ 2 ≤ w.w809109 ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)
  have w957186 : 2 * w.w809109 ≤ sc.T + 1 := by nlinarith [sq_nonneg (w.w809109 - 1)]
  have w236722 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have hβ : sc.T ≤ g.β := w236722.trans w874779
  have w869705 : 0 < g.β := by linarith
  have w320978 : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ w320978 (by omega)).trans w691213
  have w002486 : 1 ≤ g.β * sc.τ := by
    have := mul_le_mul_of_nonneg_left w665466 w869705.le
    rwa [mul_inv_cancel₀ w869705.ne'] at this
  obtain ⟨-, w768970⟩ := sc.w694196 P hP
  have hP0 : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
  have w022361 : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0 w768970 m
  have w857546 : 0 ≤ sc.Y ^ m := (pow_nonneg hP0 m).trans w022361
  have w715305 : sc.Y ^ m * sc.lo ≤ q := hq.1
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast P.2.one_lt.le)
  have w972640 : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := le_mul_of_one_le_right w857546 (by linarith)
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (by linarith)]
    push_cast
    have s1 : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (7 / 8 * sc.T) * sc.Y ^ m :=
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
            mul_le_mul_of_nonneg_left w022361 (by linarith)
        _ ≤ (7 / 8 * sc.T) * sc.Y ^ m := mul_le_mul_of_nonneg_right (by linarith) w857546
    have s2 : (7 / 8 * sc.T) * sc.Y ^ m ≤ (7 / 8 * sc.T) * sc.Y ^ m * (g.β * sc.τ) :=
      le_mul_of_one_le_right (mul_nonneg (by linarith) w857546) w002486
    have w624511 : 7 / 8 * sc.τ * (sc.Y ^ m * (g.β * sc.T)) ≤ 7 / 8 * sc.τ * (sc.Y ^ m * sc.lo) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo w857546) (by linarith)
    have w886459 : 7 / 8 * sc.τ * (sc.Y ^ m * sc.lo) ≤ 7 / 8 * sc.τ * q :=
      mul_le_mul_of_nonneg_left w715305 (by linarith)
    have e1 : (7 / 8 * sc.T) * sc.Y ^ m * (g.β * sc.τ) = 7 / 8 * sc.τ * (sc.Y ^ m * (g.β * sc.T)) := by ring
    linarith
  · have : (((P : ℕ) ^ m : ℕ) : ℝ) ≤ q := by push_cast; linarith
    exact_mod_cast this

theorem w699238 (w : w178017 L) {sd : w816080} (hc : w.w809109 ≤ sd.T) (w660186 : w.w231743 sd.ω) {ν : Type} [Fintype ν]
    [DecidableEq ν] {A : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hs : ∀ i, w849085 sd.n (A i)) {ϱ : ℝ≥0}
    (w041845 : ϱ ≤ 1) (h1 : ∀ i μ, A i 0 μ ≤ ϱ) {V V' : ν → w131897 → 𝓞 L} {x x' : w.W.M.F}
    (hx' : w.w937997 sd A V' x') (hx : w.w937997 sd A V x) {Δ : Type} [Fintype Δ] {Z : w131897 → Δ}
    (w512847 : Loc Z) (hH : H Z ≤ sd.T ^ 2) (ε : ν → 𝓞 L)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sd.lo ∧ ε i = k) (w568087 : ν → Δ → 𝓞 L)
    (hV : ∀ i, v780494 (fun o => V' i o ≠ ε i * V i o + w568087 i (Z o)) ≤ sd.τ / 8)
    (hE : ∀ P ∈ sd.ω.S, ∃ E₀ : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sd.n),
      w.w356504 P sd.n (7 / 8 * sd.τ) E₀ V ∧ Indep (fun t i => E₀ i t) Z) :
    dist (x' ⊞₂ ϱ • w851296 w.W Z) (x ⊞₂ ϱ • w851296 w.W Z) ≤ sd.e * sd.T ^ 2 := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  have hτ := sd.w282656
  have key := w315057 hc w660186 hx' hx w512847 w512847 hH hH w041845 w041845 (η := 0) fun P hP => by
    have hSp : P ∈ w.w467740 := w660186 hP
    have h7 : 7 ≤ (P : ℕ) := sd.ω.w899016 P hP
    have w006016 : sd.lo ≤ (P : ℝ) := (sd.w694196 P hP).1
    obtain ⟨E₀, w636585, w503743⟩ := hE P hP
    have hunit : ∀ i, ∃ u : (ZMod ((P : ℕ) ^ sd.n))ˣ, (u : ZMod ((P : ℕ) ^ sd.n)) = w.w293067 P sd.n (ε i) ∧
        ∀ σ : L ≃ₐ[ℚ] L, σ • ε i = ε i := by
      intro i
      rcases hε i with h | h | ⟨k, w532320, w737764, h⟩ <;> rw [h]
      · exact ⟨1, (w.w231350 hSp _).symm, fun σ => by
          first | simp | exact map_one (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ)⟩
      · refine ⟨-1, ?_, fun σ => by simp⟩
        rw [map_neg, w.w231350 hSp]
        simp
      · have w967363 : k < (P : ℕ) := by exact_mod_cast w737764.trans_le w006016
        have hcop : Nat.Coprime k ((P     : ℕ) ^ sd.n) :=
          Nat.Coprime.pow_right _ ((Nat.coprime_comm).1
            ((Nat.Prime.coprime_iff_not_dvd P.2).2 (Nat.not_dvd_of_pos_of_lt w532320 w967363)))
        refine ⟨ZMod.unitOfCoprime k hcop, by rw [ZMod.coe_unitOfCoprime, w.w541811 hSp], fun σ => ?_⟩
        first
          | (rw [← nsmul_one, smul_comm,  smul_one])
          | exact map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ) k
    choose u hu hfix using hunit
    obtain ⟨E, w515585, hcone⟩ := w251965 w hSp h7 sd.n hs h1 w512847 ε hfix u hu w568087 E₀ w636585 w503743 hV
    refine ⟨E, E₀, ⟨w515585.1, fun α σ => (w515585.2 α σ).trans (by linarith)⟩,
      ⟨w636585.1, fun α σ => (w636585.2 α σ).trans (by linarith)⟩, ?_⟩
    rw [w.w936106 hSp w512847]
    exact ((congrArg (fun y => dist y _) hcone).trans (dist_self _)).le
  linarith

end w920300.v476373.w647649

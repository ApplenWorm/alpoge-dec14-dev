import P.M70543
import P.M33369

namespace w595962

open w242173.K Matrix Complex w439130.w611278 NumberField Module MvPolynomial

variable {g M k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

open w277889 Filter Topology

private theorem w292467 {ι : Type} [Finite ι] {L : ℕ} (hL : L ≠ 0) (h₂ : Even L) {p : ι → V (Fin g)}
    (hp : ∀ x, v154270 L (p x) 0) : ∃ (S : Type) (_ : Fintype S) (δ : S → w618230 (Fin g)), (∀ s, (δ s).v223920) ∧
      ∀ γ : w618230 (Fin g), γ.v223920 → ∃ s, ∀ Ω, w421579 Ω → ∀ x, γ.w733528 Ω (p x) none = (δ s).w733528 Ω (p x) none := by
  let Φ (γ : w618230 (Fin g)) (x : ι) (Ω : {Ω : Matrix (Fin g) (Fin g) ℂ // w421579 Ω}) : ℂ := γ.w733528 Ω (p x) none
  have fin : (Φ '' {γ | γ.v223920}).Finite := by
    refine (Set.Finite.pi' fun _ : ι => Set.finite_range
      fun (q : w529675 (Fin g) L × Polynomial.nthRootsFinset (4 * L) (1 : ℂ))
        (Ω : {Ω : Matrix (Fin g) (Fin g) ℂ // w421579 Ω}) => q.2 * w324956 Ω.1 (v749107 q.1) none).subset ?_
    rintro _ ⟨γ, -, rfl⟩ x
    obtain ⟨b, η, hη, h⟩ := γ.w084924 w814561 hL h₂ (hp x)
    exact ⟨(b, ⟨η, (Polynomial.mem_nthRootsFinset (by omega) 1).2 hη⟩), funext fun Ω => (h Ω Ω.2 none).symm⟩
  refine ⟨_, fin.fintype, fun s => s.2.choose, fun s => s.2.choose_spec.1, fun γ hγ => ⟨⟨Φ γ, γ, hγ, rfl⟩, ?_⟩⟩
  intro Ω w976298 x
  exact (congrFun (congrFun (Exists.choose_spec (⟨γ, hγ, rfl⟩ : Φ γ ∈ Φ '' {γ | γ.v223920})).2 x) ⟨Ω, w976298⟩).symm

private theorem w618230.w891620.w989332 {γ : w618230 (Fin g)} {W : Matrix (Fin g) (Fin g) ℂ} (h : γ.w891620 Ω W)
    (hW : w421579 W) : ∃ c : ℂ, c ≠ 0 ∧ ∀ a, w385834 Ω a = c * γ.w733528 W a none := by
  obtain ⟨c, hc, h, -⟩ := h
  exact ⟨c, hc, fun a => by rw [h, w618230.w733528, (w814561 g W hW _).1, mul_assoc]⟩

private theorem w972078 {γ δ : w618230 (Fin g)} {W Z : Matrix (Fin g) (Fin g) ℂ} (h : γ.w891620 Ω W)
    (hW : w421579 W) (h' : δ.w891620 Ω Z) (w512847 : w421579 Z) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a, γ.w733528 W a none = c * δ.w733528 Z a none := by
  obtain ⟨c, hc, e⟩ := h.w989332 hW
  obtain ⟨d, hd, e'⟩ := h'.w989332 w512847
  exact ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, fun a => by rw [mul_assoc, ← e', e, inv_mul_cancel_left₀ hc]⟩

private theorem w618230.w831233 (γ : w618230 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) (b : w529675 (Fin g) M) :
    ∃ (a : w529675 (Fin g) M) (η : ℂ), ‖η‖ = 1 ∧ ∀ Ω, w421579 Ω → γ.w733528 Ω (v749107 a) none = η * w385834 Ω (v749107 b) := by
  obtain ⟨a, ha⟩ := γ.w936063 hM h₂ (w397813 hM dvd_rfl b)
  obtain ⟨η, hη, -, h⟩ := ha.w083027 w814561
  exact ⟨a, γ.phase (v749107 a) * η, by rw [norm_mul, γ.w814037, hη, one_mul], fun Ω w976298 => by
    rw [w618230.w733528, h Ω w976298, (w814561 g Ω w976298 _).1, mul_assoc]⟩

private theorem w618230.w592494 (γ : w618230 (Fin g)) {L : ℕ} (hL : L ≠ 0) (h₂ : Even L) {a : V (Fin g)}
    (ha : v154270 L a 0) : ∃ B, w787938 {ξ | w421579 (v348260 L ξ)} B fun ξ => γ.w733528 (v348260 L ξ) a none := by
  obtain ⟨b, η, hη, h⟩ := γ.w084924 w814561 hL h₂ ha
  refine ⟨_, ((w048753 g L b none).v319878 (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * L, by omega, hη⟩)).congr
    fun ξ hξ => ?_⟩
  rw [h _ hξ, Option.elim, one_mul]

private theorem w618230.w030783 (γ : w618230 (Fin g)) {χ : w529675 (Fin g) 2 → w529675 (Fin g) M} (hχ : w134742 χ) :
    ∃ c, v154270 2 (γ.map (v749107 (χ c))) (v422919 4 (1, 0)) := by
  obtain ⟨c, hc⟩ := hχ (γ.map.symm (v422919 4 (1, 0))) <| (γ.w819990 _ _ _).1 <| by
    rw [Equiv.apply_symm_apply]
    exact (w109969.2 ⟨_, rfl⟩).trans (γ.map_zero.v873494 four_ne_zero (by norm_num)).symm
  exact ⟨c, by simpa only [Equiv.apply_symm_apply] using (γ.w819990 _ _ _).2 hc⟩

theorem w176264 (hL : w493923 g ≤ M) (h₄ : 4 ∣ M) (hk : k ≠ 0) (r : w529675 (Fin g) (M * k)) :
    w135217 {d : Matrix (Fin g) (Fin g) ℂ × ℂˣ | w421579 d.1} (fun d a => d.2 * w071700 M d.1 a)
      fun d => d.2 * w071700 (M * k) d.1 r := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold w493923; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄)
  have w702372 : M * k ≠ 0 := mul_ne_zero hM hk
  have l₂ : Even (M * k) := h₂.mul_right k
  have p₁ (a : w529675 (Fin g) M) : v154270 (M * k) (v749107 a) 0 := w397813 w702372 (dvd_mul_right M k) a
  have p₂ (b : w529675 (Fin g) (M * k)) : v154270 (M * k) (v749107 b) 0 := w397813 w702372 dvd_rfl b
  obtain ⟨S, _, δ, mod, all⟩ := w292467 (p := Sum.elim v749107 v749107) w702372 l₂ (Sum.rec p₁ p₂)
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * (g + 1).factorial := ⟨_, rfl⟩
  have w669257 : R ≠ 0 := by rw [hR]; positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, v354052 Ω → w034953 (2 / R) Ω := hR ▸ (w561484 g).w258963
  let X : w127848 (Sym2 (Fin g)) (w529675 (Fin g) M) (w529675 (Fin g) (M * k)) S 1 :=
    { domain := {ξ | w421579 (v348260 (M * k) ξ)}
      reduced := {ξ | v354052 (v348260 (M * k) ξ)}
      null := fun s ξ a => (δ s).w733528 (v348260 (M * k) ξ) (v749107 a) none
      form := fun s ξ b => (δ s).w733528 (v348260 (M * k) ξ) (v749107 b) none
      size := fun ξ => w090844 (v348260 (M * k) ξ)
      isOpen := w187598
      isPreconnected := w487032
      w633720 := fun ξ hξ => v354052.w499241 hξ
      w270036 := fun ξ hξ t ht => w048728 hξ ht
      w839617 := fun s a => (δ s).w592494 w702372 l₂ (p₁ a)
      w400264 := fun s b => (δ s).w592494 w702372 l₂ (p₂ b)
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := (mod s').1 Ω h₁
        obtain ⟨w005195, rfl⟩ := w615091 w702372 k₁.1
        obtain ⟨c, hc, e⟩ := w972078 h₃ hξ k₃ k₁
        exact ⟨w005195, k₁, c, hc, funext fun a => e _, funext fun b => by rw [pow_one]; exact e _⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := w453894 h₁
        obtain ⟨γ, k₃, k₄⟩ := w503005 g Ω W h₁ k₂
        obtain ⟨t, ht⟩ := all γ k₃
        obtain ⟨w005195, rfl⟩ := w615091 w702372 k₁.symm
        obtain ⟨c, hc, e⟩ := w972078 h₃ hξ k₄ k₁.w499241
        refine ⟨t, w005195, k₁, c, hc, funext fun a => (e _).trans (congrArg (c * ·) (ht _ k₁.w499241 (.inl a))),
          funext fun b => ?_⟩
        rw [pow_one]
        exact (e _).trans (congrArg (c * ·) (ht _ k₁.w499241 (.inr b)))
      upper := by
        refine ⟨(M * k) ^ 2 * (2 * g + 2) * R, (10 * R) ^ (g + 1), {ξ | w034953 (1 / R) (v348260 (M * k) ξ)},
          fun ξ hξ x => le_trans ?_ (im _ hξ x), fun ξ hξ => w034953.v458770 (by positivity) hξ,
          fun ξ hξ B hB t ht => (im _ hξ).shift w669257 hB ht, fun s ξ hξ => ?_⟩
        · exact mul_le_mul_of_nonneg_right (by gcongr; norm_num) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        have w236842 (a) : ‖(δ s).w733528 (v348260 (M * k) ξ) a none‖ ≤ (10 * R) ^ (g + 1) := by
          rw [w618230.w733528, norm_mul, (δ s).w814037, one_mul]
          exact w412323 g R _ w669257 hξ _ _
        exact ⟨fun a => w236842 _, fun b => w236842 _⟩
      lower := fun s ξ hξ => by
        obtain ⟨b, hb⟩ := v354052.w801792 hξ hL
        obtain ⟨a, η, hη, e⟩ := (δ s).w831233 hM h₂ b
        exact ⟨a, by rwa [e _ (v354052.w499241 hξ), norm_mul, hη, one_mul]⟩
      compact := fun t => ⟨_, w118076 w702372 (w256963 g t), fun ξ hξ => hξ.1.w499241,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      w232633 := fun s ξ hξ u v hd => by
        refine w526190 w702372 (v354052.w752385 hξ hL (w587005 v) (c := u) fun b => ?_)
        obtain ⟨a, η, hη, e⟩ := (δ s).w831233 hM h₂ b
        have w512593 : η ≠ 0 := norm_ne_zero_iff.1 (hη.trans_ne one_ne_zero)
        have line : ContinuousAt (fun t : ℂ => ξ + t • v) 0 := by fun_prop
        have w305471 : ∀ᶠ t : ℂ in 𝓝 0, w421579 (v348260 (M * k) (ξ + t • v)) :=
          line.eventually (w187598.mem_nhds (by simpa using v354052.w499241 hξ))
        have k := (hd a).const_mul η⁻¹
        rw [e _ (v354052.w499241 hξ), mul_left_comm u, inv_mul_cancel_left₀ w512593] at k
        refine k.congr_of_eventuallyEq (w305471.mono fun t ht => ?_)
        simp only [e _ ht, inv_mul_cancel_left₀ w512593, ← w945310] }
  by_cases w976298 : ∃ Ω : Matrix (Fin g) (Fin g) ℂ, w421579 Ω
  swap
  · exact ⟨1, Polynomial.monic_one, fun d hd => (w976298 ⟨_, hd⟩).elim⟩
  obtain ⟨Ω, w976298⟩ := w976298
  obtain ⟨γ, hγ, -⟩ := w503005 g Ω Ω w976298 .refl
  obtain ⟨s, -⟩ := all γ hγ
  have back (Ω) (w976298 : w421579 Ω) : ∃ ξ, w421579 (v348260 (M * k) ξ) ∧ ∃ c : ℂ, c ≠ 0 ∧
      ∀ a, w385834 Ω a = c * (δ s).w733528 (v348260 (M * k) ξ) a none := by
    obtain ⟨W, hW, h⟩ := (mod s).1 Ω w976298
    obtain ⟨ξ, rfl⟩ := w615091 w702372 hW.1
    exact ⟨ξ, hW, h.w989332 hW⟩
  obtain ⟨χ, hχ, w013014⟩ := w501563 w814561 w359012 hM h₄ w976298
  have decay : X.w155511 χ (Real.pi / (32 * (g + 1).factorial)) := by
    refine ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩
    obtain ⟨c, hc⟩ := (δ t).w030783 hχ
    refine ⟨c, le_trans (le_of_eq ?_) (v354052.w233724 hξ hc)⟩
    change ‖(δ t).w733528 _ _ none‖ = _
    rw [w618230.w733528, norm_mul, (δ t).w814037, one_mul, (w814561 g _ (v354052.w499241 hξ) _).1]
  refine (X.w091992 one_ne_zero decay (by positivity) s ?_ r).transfer MvPolynomial.X fun d hd => ?_
  · obtain ⟨ξ, hξ, c, -, e⟩ := back Ω w976298
    exact ⟨ξ, hξ, fun a => right_ne_zero_of_mul (e _ ▸ w013014 a)⟩
  · obtain ⟨ξ, hξ, c, hc, e⟩ := back d.1 hd
    refine ⟨(ξ, d.2 * Units.mk0 c hc), hξ, ?_, fun a => ?_⟩
    · simp only [X, w071700, e, pow_one, Units.val_mul, Units.val_mk0, mul_assoc]
    · simp only [X, w071700, e, aeval_X, Units.val_mul, Units.val_mk0, mul_assoc]

end w595962

module
public import P.M11504
public import P.M63347
public import P.M22662
public import P.M38226
public import P.M61676
import P.M36861
import P.M95714
import P.M06879

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w075803 w075803.w700974

theorem w801159 {R : w913560} (S : v232698 R) (w374330 w978420 : ℕ → ℝ)
    (ζ : ∀ p : ℕ × Nat.Primes, w745122 (p := p.2) (S.A.res p.2) R.n)
    (lim : Tendsto (fun i => w374330 i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (w578758 : Tendsto (fun i => w978420 i / S.lam i) (R.U : Filter ℕ) (𝓝 S.κ₁))
    (zeta : ∀ᶠ p in R.w113581, w216828 (ζ p) (w374330 p.1) (w978420 p.1) (S.lam p.1))
    (w305471 : ∀ ε > 0, ∀ᶠ p in R.w113581, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → w131897 → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), w369767 (fun ω α => E α ω) →
      dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1) :
    ∃ S' : v232698 R, S'.κ = S.κ ∧ S'.κ₁ = S.κ₁ ∧ S'.w374330 = w374330 ∧
      ∀ q : ∀ p : ℕ × Nat.Primes, ∀ W : w080701.w630197 p.2, w745122 (p := p.2) W R.n → Prop,
        (∀ᶠ p in R.w113581, q p _ (ζ p)) → ∀ᶠ p in R.w113581, q p _ (S'.ζ p) := by
  refine ⟨{ S with
      w374330 := w374330, w978420 := w978420, w590038 := lim, w527027 := w578758, ζ := ζ, w870895 := zeta,
      w305037 := fun α γ a k ε w713276 ha hε => w480668.w522722 lim w305471 k w713276 ha hε,
      lift := fun z hz j => ?_ }, rfl, rfl, rfl, fun q h => h⟩
  obtain ⟨L, y, E, hL, hy, hD, hE, red⟩ := S.lift z hz j
  exact ⟨L, y, E, hL, hy, hD, hE, w480668.w021872 w305471 hE.1 red⟩

theorem w478078 {A : v746865} (d : v622112 A) {C} (hA : d.w339979 C) {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1)
    (R : w913560) : ∃ S : v232698 R, S.κ = (1 - θ ^ 2) / 2 ∧ S.κ₁ = 1 - θ ∧
      ∀ᶠ p in R.w113581, v307400 (S.ζ p) (S.w374330 p.1) := by
  obtain ⟨b, C', Λ, ζ, ζ', hb, hT, hκ, hκ₁⟩ := w480668.w268871 (w472999 d hA) R.n h0 h1
  have w073787 : Tendsto R.J (R.U : Filter ℕ) atTop := R.w513829.mono_left R.hU
  have w865349 : ∀ᶠ i in atTop, 3 ≤ Real.log (R.J i) := R.w513829.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  have hT₁ := hT.mono fun _ h => h.1
  let S : v232698 R :=
    { A := A, d := d, c₀ := C, hA := hA, lam := fun i => w682037 b (R.J i)
      w838450 := tendsto_nat_ceil_atTop.comp ((w907137 (by omega)).comp R.w513829)
      w571296 := w865349.mono fun i h => (le_self_pow₀ (by linarith) (by omega)).trans w894491
      w084376 := by
        filter_upwards [w865349, R.w513829.eventually (w839528 (b + 1) (s := 1 / 20) (by norm_num))]
          with i h h'
        exact (w133139 h).trans h'
      κ := (1 - θ ^ 2) / 2, κ₁ := 1 - θ, w664480 := by nlinarith
      w374330 := fun i => w927159 (R.J i) (Λ (R.J i)), w978420 := fun i => w394330 (R.J i) (Λ (R.J i))
      w590038 := hκ.comp w073787, w527027 := hκ₁.comp w073787
      ζ := fun p => ζ (R.J p.1) p.2
      w870895 := w348734 hT₁
      w305037 := fun α γ a k ε w713276 ha hε => w112409 hT₁ hκ k w713276 ha hε
      lift := fun z hz j => v768555 hA hb hT₁ hκ hz j }
  have w453731 : ∀ᶠ p in R.w113581, w480668.w703644 (w700974.v066965 (R.J p.1)) (Λ (R.J p.1)) (w682037 b (R.J p.1))
      (ζ' (R.J p.1) p.2) (ζ (R.J p.1) p.2) := by
    filter_upwards [R.w150986.eventually (w578634 (R := R) hT), w595602 (R := R)] with p h hw
    exact h.2 p.2 hw.1 hw.2
  have w483221 : ∀ᶠ J in atTop, 0 < w700974.v066965 J ∧ w700974.v066965 J < 1 / 4 ∧ ∀ l ∈ Λ J, 0 < l :=
    hT₁.mono fun J h => ⟨(w684300 h.w865349).1, (w684300 h.w865349).2, fun l hl => (h.mem l hl).1⟩
  have lim : Tendsto (fun i => w262536 (w700974.v066965 (R.J i)) (Λ (R.J i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 S.κ) := by
    refine (w480668.w426280 (f := fun J => w927159 J (Λ J)) (l := fun J => (w682037 b J : ℝ) ^ 2)
      (g := fun J => w262536 (w700974.v066965 J) (Λ J)) 2 (fun _ => by positivity) hκ ?_).comp w073787
    exact w483221.mono fun J h => w480668.w365669 h.1 h.2.1 h.2.2
  have w578758 : Tendsto (fun i => w207313 (w700974.v066965 (R.J i)) (Λ (R.J i)) / (S.lam i : ℝ)) (R.U : Filter ℕ)
      (𝓝 S.κ₁) := by
    refine (w480668.w426280 (f := fun J => w394330 J (Λ J)) (l := fun J => (w682037 b J : ℝ))
      (g := fun J => w207313 (w700974.v066965 J) (Λ J)) 1 (fun _ => by positivity) hκ₁ ?_).comp w073787
    refine w483221.mono fun J h => ?_
    obtain ⟨lo, hi⟩ := w480668.w438767 h.1 h.2.1 h.2.2
    exact ⟨lo, by rwa [pow_one]⟩
  have w305471 : ∀ ε > 0, ∀ᶠ p in R.w113581, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → w131897 → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), w369767 (fun ω α => E α ω) →
      dist (ζ' (R.J p.1) p.2 E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1 := by
    intro ε hε
    have small : ∀ᶠ J in atTop, √(2 * R.n) * w700974.v066965 J ≤ ε :=
      ((w442390.const_mul _).eventually (gt_mem_nhds (by rwa [mul_zero]))).mono fun _ h => h.le
    filter_upwards [w453731, R.w150986.eventually (w578634 (R := R) small)] with p h hs σ _ _ E a hE
    refine (h.w305471 E a hE).trans ?_
    rw [NNReal.coe_natCast]
    gcongr
  obtain ⟨S', e, e₁, hkp, hq⟩ := w801159 S _ _ (fun p => ζ' (R.J p.1) p.2) lim w578758
    (w453731.mono fun _ h => h.w870895) w305471
  refine ⟨S', e, e₁, ?_⟩
  rw [hkp]
  exact hq (fun p _ c => v307400 c (w262536 (w700974.v066965 (R.J p.1)) (Λ (R.J p.1)))) (w453731.mono fun _ h => h.exact)

end w357961.w560388
